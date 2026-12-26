module

public import MolecularGround.Analysis.CompactForms
public import MolecularGround.Analysis.RegularClosability
public import MolecularGround.Proofs.LowestOrbital
public import MolecularGround.Proofs.RealParts

/-!
# The orbital equations give a ground state

Let `v` be a regular potential with orbital equations. The lower bound in these equations bounds the
form of `v` on test functions, so `v` is in `𝒞₂`. An occupied orbital `φ` is the limit of `χₖ φ`
with cutoffs `χₖ`. The form of `(χⱼ - χₖ) φ` is small, because the gradients of the cutoffs are
small. So `φ` is in the domain of the closed form, and the value is the orbital energy
(`IsOrbitalSolution.hasClosedFormValue`). The lower bound extends to the closed form. By Bessel's
inequality its sum over the orbitals of another density matrix is at least the energy of `γ`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

public section

namespace MolecularGround

/-- **The value of the closed form** at a solution of the orbital equation. -/
theorem IsOrbitalSolution.hasClosedFormValue {v φ : R3 → ℝ} {dφ : Fin 3 → R3 → ℝ} {ε : ℝ}
    (h : IsOrbitalSolution v φ dφ ε) (hv : InClosableClass ℝ v) :
    HasClosedFormValue v φ (ε * ∫ x, φ x ^ 2) := by
  obtain ⟨χ, C, hC, hχ, hχ1, hχe, hχd, -⟩ := exists_cutoff (Fin 3)
  have hz : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have hφ := h.hasH1Gradient.memLp
  have hL : L2Limit Set.univ (fun k x => χ k x * φ x) φ := by
    simpa using (L2Limit.of_integral_sq_sub (fun _ : ℕ => hφ) hφ (by simp)).smul_tendsto
      (b := fun _ => 1) (fun k => (hχ k).smooth.continuous.aestronglyMeasurable) hχ1
      (ae_of_all _ fun x => tendsto_const_nhds.congr' ((hχe x).mono fun k hk => hk.symm))
  -- the values at the product with a test function
  let q : (R3 → ℝ) → ℝ := fun ζ => ∫ x, formDensity v ε (fun x => ζ x * φ x)
    (fun i x => ζ x * dφ i x + partialDeriv i ζ x * φ x) (fun x => ζ x * φ x)
    (fun i x => ζ x * dφ i x + partialDeriv i ζ x * φ x) x
  have hq : ∀ {ζ}, IsTest ζ →
      HasClosedFormValue v (fun x => ζ x * φ x) (q ζ + ε * ∫ x, (ζ x * φ x) ^ 2) := fun {ζ} hζ => by
    have h1 := (IsLocalH1.of_contDiff hζ.smooth).mul isOpen_univ h.isLocalH1
    have h2 := (integral_formDensity hv.locallyIntegrable ε h1 hζ.compact.mul_right h1).2
    convert h1.hasClosedFormValue hv.locallyIntegrable hζ.compact.mul_right using 1
    simp only [q, h2, ← sq, sub_add_cancel]
  have hq0 : ∀ {ι : Type} {l : Filter ι} {ζ : ι → R3 → ℝ} {c : ι → ℝ}, (∀ k, IsTest (ζ k)) →
      (∀ k i x, |partialDeriv i (ζ k) x| ≤ c k) → Tendsto c l (𝓝 0) →
      Tendsto (fun k => q (ζ k)) l (𝓝 0) := fun {ι l ζ c} h1 h2 h3 =>
    squeeze_zero (fun k => (h.form_smul_mem_Icc hv.locallyIntegrable (h1 k) (h2 k)).1)
      (fun k => (h.form_smul_mem_Icc hv.locallyIntegrable (h1 k) (h2 k)).2)
      (by simpa using ((h3.pow 2).const_mul (3 / 2)).mul_const (∫ x, φ x ^ 2))
  refine (formDataOfInC2 v hv).hasClosedFormValue_of_tendsto hL.memLp hφ hL.tendsto
    (fun k => hq (hχ k)) ?_
    (D := fun p => q (χ p.1 - χ p.2) + ε * ∫ x, (χ p.1 x * φ x - χ p.2 x * φ x) ^ 2)
    (fun p => ?_) ?_
  · simpa only [zero_add, Real.norm_eq_abs, sq_abs] using
      (hq0 hχ hχd hz).add (hL.tendsto_integral_sq.const_mul ε)
  · have h1 := hq (isTest_sub (hχ p.1) (hχ p.2))
    simp only [Pi.sub_apply, sub_mul] at h1
    exact h1
  · have h1 := hq0 (l := atTop) (fun p : ℕ × ℕ => isTest_sub (hχ p.1) (hχ p.2)) (fun p i x => by
      rw [partialDeriv_sub (hχ p.1) (hχ p.2)]
      exact (abs_sub _ _).trans (add_le_add (hχd p.1 i x) (hχd p.2 i x))) (by
      simpa [prod_atTop_atTop_eq] using (hz.comp tendsto_fst).add (hz.comp tendsto_snd))
    simpa using h1.add ((TendstoL2.tendsto_integral_sub_sq hL.memLp hL.tendsto).const_mul ε)

/-- The orbital equations give a ground state. -/
theorem orbitalEquationsGiveGround : OrbitalEquationsGiveGround := by
  intro mol N ρ v γ g F ε μ hρ h hv
  have h2 : ∀ i ∈ F, γ.occupation i = 2 := fun i => (h.mem_iff i).1
  have h0 : ∀ i ∈ F, γ.occupation i ≠ 0 := fun i hi => by rw [h2 i hi]; norm_num
  have hε : ∀ i ∈ F, ε i - μ ≤ 0 := fun i hi => sub_nonpos.2 (h.energy_le i (h0 i hi)).1
  -- the lower bound on test functions and in the domain of the closed form
  have b1 : ∀ a : R3 → ℝ, IsTest a → μ * (∫ x, ‖a x‖ ^ 2) +
      ∑ i ∈ F, (ε i - μ) * (∫ x, γ.orbital i x * a x) ^ 2 ≤ potentialForm v a := fun a ha => by
    simpa only [potentialForm, Real.norm_eq_abs, sq_abs, mul_comm (a _)] using
      h.lower_bound a _ (ha.smooth.continuous.memLp_of_hasCompactSupport ha.compact) ha.compact
        ha.hasH1Gradient
  have b2 : ∀ {f : R3 → ℝ} {E : ℝ}, MemLp f 2 volume → HasClosedFormValue v f E →
      μ * (∫ x, ‖f x‖ ^ 2) + ∑ i ∈ F, (ε i - μ) * (∫ x, γ.orbital i x * f x) ^ 2 ≤ E := by
    rintro f E hf ⟨u, hu, hL, hE⟩
    have h1 : L2Limit Set.univ u f := ⟨fun k => (hu.1 k).memLp, hf, hL, by simp, by simp⟩
    exact le_of_tendsto_of_tendsto' ((h1.tendsto_integral_sq.const_mul μ).add
      (tendsto_finsetSum F fun i hi =>
        ((h1.tendsto_integral_smul (γ.memLp i (h0 i hi))).pow 2).const_mul (ε i - μ))) hE
      fun k => b1 _ (hu.1 k)
  have hC : InClosableClass ℝ v := by
    refine hv.inClosableClass h.locallyIntegrable
      ⟨-(μ + ∑ i ∈ F, (ε i - μ)), fun a ha => le_trans ?_ (b1 a ha)⟩
    rw [neg_neg, add_mul, Finset.sum_mul]
    refine add_le_add_right (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonpos_left ?_ (hε i hi)) _
    have h1 := (Finset.single_le_sum (fun i _ => sq_nonneg _) hi).trans
      (h.sum_sq_integral_le ha.memLp)
    simpa only [Real.norm_eq_abs, sq_abs, mul_comm (a _)] using h1
  refine ⟨hC, μ * N + ∑ i ∈ F, 2 * (ε i - μ), ⟨ε, fun i hi => ?_, ?_⟩, ?_⟩
  · have h1 := (h.isOrbitalSolution hρ hi).hasClosedFormValue hC
    have h3 := γ.integral_norm_sq_orbital hi
    simp only [Real.norm_eq_abs, sq_abs] at h3
    rwa [h3, mul_one] at h1
  · rw [← Finset.sum_congr rfl fun i hi => by rw [← h2 i hi]]
    refine ((γ.trace.mul_left μ).add (hasSum_sum_of_ne_finset_zero (s := F)
      (f := fun i => γ.occupation i * (ε i - μ)) fun i hi => ?_)).congr_fun fun i => by ring
    by_cases h1 : γ.occupation i = 0
    · rw [h1, zero_mul]
    · rw [(h.energy_le i h1).2 hi, sub_self, mul_zero]
  · rintro γ' E' ⟨e, he, hE⟩
    refine le_of_tendsto_of_tendsto' ((γ'.trace.mul_left μ).add_const _) hE fun s => ?_
    have h1 : ∀ j ∈ s, μ * γ'.occupation j + ∑ i ∈ F, (ε i - μ) *
        (γ'.occupation j * ‖∫ x, ⟪γ'.orbital j x, γ.orbital i x⟫_ℝ‖ ^ 2) ≤ γ'.occupation j * e j :=
      fun j _ => by
        by_cases hj : γ'.occupation j = 0
        · simp [hj]
        · have h3 := mul_le_mul_of_nonneg_left (b2 (γ'.memLp j hj) (he j hj))
            (γ'.occupation_nonneg j)
          rw [γ'.integral_norm_sq_orbital hj] at h3
          refine le_of_eq_of_le ?_ h3
          rw [mul_add, Finset.mul_sum]
          refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ => ?_)
          simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply, mul_comm (γ.orbital i _)]
          ring
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    refine add_le_add_right (Finset.sum_le_sum fun i hi => ?_) _
    rw [← Finset.mul_sum, mul_comm 2]
    refine mul_le_mul_of_nonpos_left ?_ (hε i hi)
    refine (γ'.sum_norm_integral_inner_sq_le (γ.memLp i (h0 i hi)) s).trans_eq ?_
    rw [γ.integral_norm_sq_orbital (h0 i hi), mul_one]

end MolecularGround
