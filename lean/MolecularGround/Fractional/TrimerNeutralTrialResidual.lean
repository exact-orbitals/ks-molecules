module

public import MolecularGround.Fractional.TrimerNeutralOrderedTrial
public import MolecularGround.Fractional.TrimerProductDifferential
public import MolecularGround.Analysis.LocalTagLinearity

/-! Uniform residual of the physical mirror-even localized spin trial. -/

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

variable {D R K : ℝ} (g : EquilateralTrimer D) (T : AtomicTrial R K)

private def weight (σ : Spins 3) (p : Equiv.Perm (Fin 3)) : ℂ :=
  ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((Equiv.Perm.sign p : ℤ) : ℂ) *
    (evenSiteSign (σ ∘ p.symm) : ℂ) / (Real.sqrt 2 : ℝ)

private theorem weight_le (σ : Spins 3) (p : Equiv.Perm (Fin 3)) : ‖weight σ p‖ ≤ 1 := by
  have hq (σ' : Spins 3) : ‖(evenSiteSign σ' : ℂ)‖ ≤ 1 := by
    unfold evenSiteSign
    split_ifs <;> norm_num
  have hπ : ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [h]
  have h₂ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h₆ : 1 ≤ Real.sqrt 6 := Real.one_le_sqrt.mpr (by norm_num)
  unfold weight
  rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,hπ,mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 6),
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2)]
  exact (div_le_self (by positivity) h₂).trans
    ((mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 h₆) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hq (σ ∘ p.symm)))

private theorem evenOrderedTrial_sum (σ : Spins 3) :
    (fun x => evenOrderedTrial g T x σ) =
      ∑ p : Equiv.Perm (Fin 3), weight σ p • T.product g p := by
  funext x
  rw [evenOrderedTrial_expansion, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = weight σ p * T.product g p x
  unfold weight
  ring

/-- The fixed-spin trial is a smooth compact configuration test. -/
theorem evenOrderedTrial_component_test (σ : Spins 3) :
    IsTest (fun x => evenOrderedTrial g T x σ) := by
  rw [evenOrderedTrial_sum]
  have hp (p : Equiv.Perm (Fin 3)) : IsTest (weight σ p • T.product g p) := by
    have h : IsTest (T.product g p) := AtomicProfile.siteProduct_test g T p
    change IsTest (fun x => weight σ p • T.product g p x)
    exact ⟨h.smooth.const_smul _, h.compact.comp_left (g := fun x => weight σ p • x) (smul_zero _)⟩
  classical
  have hsum (s : Finset (Equiv.Perm (Fin 3))) : IsTest (∑ p ∈ s, weight σ p • T.product g p) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨contDiff_const,by simp [HasCompactSupport]⟩
    | @insert i s hi hs =>
      rw [Finset.sum_insert hi]
      exact ⟨(hp i).smooth.add hs.smooth,(hp i).compact.add hs.compact⟩
  exact hsum Finset.univ

/-- Trial residual in each fixed spin component. The number of ordered
assignment terms is six and all coefficients have norm at most one. -/
theorem evenOrderedTrial_residual {A : ℝ} {S : AtomicTrial (D / 8) K}
    (hS : AtomicProfile.Accurate S A) (hD : 0 < D) (σ : Spins 3) :
    let u := fun x => evenOrderedTrial g S x σ
    let E := AtomicProfile.referenceEnergy D 3
    MemLp (g.molecule.shifted E u (Δ u)) 2 volume ∧
      (∫ x, ‖g.molecule.shifted E u (Δ u) x‖ ^ 2) ≤
        36 * AtomicProfile.residualConstant A 3 / D ^ 4 := by
  let u := fun x => evenOrderedTrial g S x σ
  let E := AtomicProfile.referenceEnergy D 3
  let pWave := fun p : Equiv.Perm (Fin 3) => S.product g p
  let r := fun p => g.molecule.shifted E (pWave p) (Δ (pWave p))
  have hs (p : Equiv.Perm (Fin 3)) :
      MemLp (r p) 2 volume ∧
        (∫ x, ‖r p x‖ ^ 2) ≤ AtomicProfile.residualConstant A 3 / D ^ 4 :=
    AtomicProfile.Accurate.product_residual g p hS hD (Or.inr rfl) p.injective
  have hTest (p : Equiv.Perm (Fin 3)) : IsTest (pWave p) :=
    AtomicProfile.siteProduct_test g S p
  have hΔ (x : Config 3) : Δ u x = ∑ p : Equiv.Perm (Fin 3), weight σ p • Δ (pWave p) x := by
    rw [show u = ∑ p : Equiv.Perm (Fin 3), weight σ p • pWave p from evenOrderedTrial_sum g S σ]
    change Δ (fun y => ∑ p : Equiv.Perm (Fin 3), weight σ p • pWave p y) x = _
    rw [laplacian_sum_on isOpen_univ (Set.mem_univ x) (fun p _ =>
      ((hTest p).smooth.const_smul (weight σ p)).contDiffOn)]
    exact Finset.sum_congr rfl fun p _ =>
      InnerProductSpace.laplacian_smul (weight σ p) ((hTest p).smooth.contDiffAt.of_le (by simp))
  have hR : g.molecule.shifted E u (Δ u) = ∑ p : Equiv.Perm (Fin 3), weight σ p • r p := by
    funext x
    unfold Molecule.shifted
    rw [hΔ, show u x = ∑ p : Equiv.Perm (Fin 3), weight σ p • pWave p x by
      rw [show u = ∑ p : Equiv.Perm (Fin 3), weight σ p • pWave p from evenOrderedTrial_sum g S σ,
        Finset.sum_apply]; rfl, Finset.smul_sum, Finset.smul_sum, Finset.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [r, Molecule.shifted, Pi.smul_apply]
    module
  rw [show u = (fun x => evenOrderedTrial g S x σ) from rfl] at hR
  change MemLp (g.molecule.shifted E u (Δ u)) 2 volume ∧ _
  rw [hR]
  have hm (p : Equiv.Perm (Fin 3)) := (hs p).1.const_smul (weight σ p)
  have hMem : MemLp (∑ p : Equiv.Perm (Fin 3), weight σ p • r p) 2 volume := by
    rw [show (∑ p : Equiv.Perm (Fin 3), weight σ p • r p) = fun x =>
        ∑ p : Equiv.Perm (Fin 3), (weight σ p • r p) x from funext fun x => Finset.sum_apply x _ _]
    exact memLp_finsetSum (s := Finset.univ) (fun p _ => hm p)
  refine ⟨hMem,?_⟩
  have hh := integral_sq_norm_sum_le hm
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial] at hh
  refine hh.trans ?_
  have hI (p : Equiv.Perm (Fin 3)) :
      (∫ x, ‖weight σ p • r p x‖ ^ 2) ≤ AtomicProfile.residualConstant A 3 / D ^ 4 := by
    refine (integral_mono ((hm p).integrable_norm_pow two_ne_zero)
      ((hs p).1.integrable_norm_pow two_ne_zero) fun x => ?_).trans (hs p).2
    change ‖weight σ p • r p x‖ ^ 2 ≤ ‖r p x‖ ^ 2
    rw [norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (weight_le σ p)) 2
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hI p
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial, nsmul_eq_mul] at hSum
  exact (mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring)

end MolecularGround.Fractional.Trimer.AtomicTrial
