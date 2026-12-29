module

public import MolecularGround.Fractional.FiniteContactSquareRoot
public import MolecularGround.Fractional.InverseStatements
public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Statements.Density

/-!
# Finite mixtures of regular contact densities

Sector representatives enter as explicit inputs. The transfer is independent
of the identification of the diagonal blocks of a Fock ground state.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal Laplacian

public section

namespace MolecularGround.Fractional

variable {ι : Type*} [Fintype ι]

private theorem weighted_weakLaplacian {d l : ι → R3 → ℝ} (w : ι → ℝ)
    (hd : ∀ i, Integrable (d i)) (hl : ∀ i, IsWeakLaplacian (d i) (l i)) :
    IsWeakLaplacian (fun x => ∑ i, w i * d i x) (fun x => ∑ i, w i * l i x) := by
  refine ⟨locallyIntegrable_iff.mpr fun K hK => ?_, fun η hη => ?_⟩
  · exact integrable_finsetSum _ fun i _ => ((hl i).locallyIntegrable.integrableOn_isCompact hK).const_mul _
  · have hI (i : ι) : Integrable fun x => d i x * Δ η x := by
      simpa only [smul_eq_mul, mul_comm] using
        (hd i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          hη.laplacian.smooth.continuous hη.laplacian.compact
    have hJ (i : ι) : Integrable fun x => l i x * η x := by
      simpa only [smul_eq_mul, mul_comm] using
        (hl i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.compact
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => (hI i).const_mul _),
      integral_finsetSum _ (fun i _ => (hJ i).const_mul _)]
    simp_rw [integral_const_mul, (hl _).weak η hη]

private theorem weighted_remainder_bound {mol : Molecule} {d l : ι → R3 → ℝ} {w C : ι → ℝ}
    {K : Set R3} (hw : ∀ i, 0 ≤ w i)
    (hC : ∀ i, ∀ᵐ x, x ∈ K → |l i x + 4 * mol.potential x * d i x| ≤ C i) :
    ∀ᵐ x, x ∈ K →
      |(∑ i, w i * l i x) + 4 * mol.potential x * (∑ i, w i * d i x)| ≤ ∑ i, w i * C i := by
  filter_upwards [ae_all_iff.2 hC] with x hx hxK
  have he : (∑ i, w i * l i x) + 4 * mol.potential x * (∑ i, w i * d i x) =
      ∑ i, w i * (l i x + 4 * mol.potential x * d i x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hx i hxK) (hw i))

/-- The signed Coulomb remainder is linear in the finite mixture. -/
theorem weighted_contact_laplacian {mol : Molecule} {d l : ι → R3 → ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, Integrable (d i)) (hl : ∀ i, IsWeakLaplacian (d i) (l i))
    (hb : ∀ i, IsLocallyBounded (fun x => l i x + 4 * mol.potential x * d i x)) :
    IsWeakLaplacian (fun x => ∑ i, w i * d i x) (fun x => ∑ i, w i * l i x) ∧
      IsLocallyBounded (fun x => (∑ i, w i * l i x) + 4 * mol.potential x * (∑ i, w i * d i x)) := by
  refine ⟨weighted_weakLaplacian w hd hl, fun K hK => ?_⟩
  choose C hC using fun i => hb i K hK
  exact ⟨∑ i, w i * C i, weighted_remainder_bound hw hC⟩

/-- The global estimates also pass to the mixture when supplied for each sector. -/
theorem weighted_contact_laplacian_global {mol : Molecule} {d l : ι → R3 → ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, Integrable (d i)) (hl : ∀ i, IsWeakLaplacian (d i) (l i))
    (hL : ∀ i, Integrable (l i))
    (hb : ∀ i, ∃ C, ∀ᵐ x, |l i x + 4 * mol.potential x * d i x| ≤ C) :
    IsWeakLaplacian (fun x => ∑ i, w i * d i x) (fun x => ∑ i, w i * l i x) ∧
      Integrable (fun x => ∑ i, w i * l i x) ∧
      ∃ C, ∀ᵐ x, |(∑ i, w i * l i x) + 4 * mol.potential x * (∑ i, w i * d i x)| ≤ C := by
  choose C hC using hb
  refine ⟨weighted_weakLaplacian w hd hl, integrable_finsetSum _ fun i _ => (hL i).const_mul _,
    ∑ i, w i * C i, ?_⟩
  exact (weighted_remainder_bound (K := Set.univ) hw (fun i => (hC i).mono fun _ hx _ => hx)).mono
    fun _ hx => hx (Set.mem_univ _)

private theorem contact_laplacian_upper {mol : Molecule} {ρ l : R3 → ℝ}
    (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (hb : IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x)) :
    ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → l x ≤ C * ρ x := by
  intro K hK
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    obtain ⟨C, hC⟩ := hb K hK
    refine ⟨|C| / ρ z, ?_⟩
    filter_upwards [hC] with x hx hxK
    have hV : 0 ≤ mol.potential x := Finset.sum_nonneg fun a _ =>
      div_nonneg (mol.charge_pos a).le dist_nonneg
    have hterm := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hV) (hp x).le
    have habs := (le_abs_self (l x + 4 * mol.potential x * ρ x)).trans
      ((hx hxK).trans (le_abs_self C))
    have hm : ρ z ≤ ρ x := hmin hxK
    calc
      l x ≤ |C| := by linarith
      _ = (|C| / ρ z) * ρ z := (div_mul_cancel₀ _ (hp z).ne').symm
      _ ≤ (|C| / ρ z) * ρ x := mul_le_mul_of_nonneg_left hm (div_nonneg (abs_nonneg _) (hp z).le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, ae_of_all _ fun x hx => (hne ▸ hx).elim⟩

/-- A finite weighted sum of positive regular nonvacuum sector representatives,
with vacuum density zero, has all local regularity needed by the real-mean inverse.
The weights need only be nonnegative. The positive mass is their weighted trace. -/
theorem finiteContactDensity {mol : Molecule} {N : ℝ} (n : ι → ℕ)
    (d : ι → R3 → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h0 : ∀ i, n i = 0 → d i = 0)
    (hreg : ∀ i, n i ≠ 0 → IsRegularDensity mol (n i) (d i) ∧ ∀ x, 0 < d i x)
    (hN : 0 < N) (htrace : ∑ i, w i * (n i : ℝ) = N) :
    let ρ := fun x => ∑ i, w i * d i x
    PositiveRegularDensity N ρ ∧ LocallyLipschitz ρ ∧
      ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x) := by
  classical
  let ρ := fun x => ∑ i, w i * d i x
  have hr (i : ι) : IsRegularDensity mol (n i) (d i) := by
    by_cases hi : n i = 0
    · rw [hi, h0 i hi]
      refine ⟨by simp, by simp, by simp, LocallyLipschitz.const 0, ?_, ?_, ?_⟩
      · have hz : HasH1Gradient (fun _ : R3 => (0 : ℝ)) (fun _ _ => 0) :=
          ⟨MemLp.zero, fun _ => MemLp.zero, fun η hη j => by simp⟩
        exact ⟨_, by simpa using hz⟩
      · exact ⟨0, ⟨locallyIntegrable_const 0, by simp⟩, fun K _ => ⟨0, by simp⟩⟩
      · exact contDiffOn_const
    · exact (hreg i hi).1
  have hnonvac : ∃ i, 0 < w i ∧ n i ≠ 0 := by
    by_contra! hn
    have he : ∑ i, w i * (n i : ℝ) = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hwi : 0 < w i
      · rw [hn i hwi]; simp
      · rw [(le_of_not_gt hwi).antisymm (hw i), zero_mul]
    linarith
  obtain ⟨i, hi, hni⟩ := hnonvac
  have hp (x : R3) : 0 < ρ x :=
    (mul_pos hi ((hreg i hni).2 x)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) ((hr j).nonneg x)) (Finset.mem_univ i))
  have hlip : LocallyLipschitz ρ := by
    have haux (s : Finset ι) : LocallyLipschitz (fun x => ∑ j ∈ s, w j * d j x) := by
      induction s using Finset.induction_on with
      | empty => simpa using (LocallyLipschitz.const (α := R3) (0 : ℝ))
      | insert j s hjs ih =>
        simp only [Finset.sum_insert hjs]
        have hweighted : LocallyLipschitz (fun x => w j * d j x) := by
          intro x
          obtain ⟨C, U, hU, hC⟩ := (hr j).locallyLipschitz x
          let W : ℝ≥0 := ⟨w j, hw j⟩
          refine ⟨W * C, U, hU, LipschitzOnWith.of_dist_le_mul ?_⟩
          intro y hy z hz
          have hle := hC.dist_le_mul y hy z hz
          rw [Real.dist_eq] at hle ⊢
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw j)]
          change w j * |d j y - d j z| ≤ (w j * (C : ℝ)) * dist y z
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hle (hw j)
        exact hweighted.add ih
    exact haux Finset.univ
  have hI : Integrable ρ := integrable_finsetSum _ fun j _ => (hr j).integrable.const_mul _
  have hm : ∫ x, ρ x = N := by
    unfold ρ
    rw [integral_finsetSum _ fun j _ => (hr j).integrable.const_mul _]
    simp_rw [integral_const_mul, (hr _).integral]
    exact htrace
  have hsmooth : ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ :=
    ContDiffOn.sum fun j _ => contDiffOn_const.mul (hr j).smooth
  choose l hl using fun j => (hr j).laplacian
  obtain ⟨hlap, hbound⟩ := weighted_contact_laplacian hw (fun j => (hr j).integrable)
    (fun j => (hl j).1) (fun j => (hl j).2)
  exact ⟨⟨hN, hlip.continuous, hp, hI, hm,
      rootGradient_weighted_sum (fun j => (hr j).nonneg) hw (fun j => (hr j).sqrt_memH1),
      ⟨_, hlap, contact_laplacian_upper hlip.continuous hp hbound⟩⟩,
    hlip, hsmooth, ⟨_, hlap, hbound⟩⟩

end MolecularGround.Fractional
