module

public import MolecularGround.Fractional.TrimerIonMomentTail
public import MolecularGround.Fractional.TrimerTaggedGroundSource

/-! The actual normalized spin-summed tagged source with its monopole removed. -/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The normalized right side of the exact projected neutral equation after
moving the ionization and common Coulomb monopole to its left side. -/
def normalizedProjectedUpSource {mol : Molecule} (e : Division 3 1 2)
    (neutral : State mol 3) (ion : State mol 2) (w : Config 1 → ℝ) (X : Config 1) : ℂ :=
  (w X)⁻¹ • (projectedUpGroundSource e neutral ion X -
    (2 * (ion.energy - neutral.energy - 1 / ‖pos X 0‖)) • projectedUpGround e neutral ion X)

private theorem realProjection_split {mol : Molecule} (e : Division 3 1 2)
    (X : Config 1) (I : ℝ) {φ : Config 2 → ℝ} {U : Config 3 → ℂ}
    (hφ : MemLp φ 2 volume) (hU : MemLp (fun y => U (e.join X y)) 2 volume)
    (hV : MemLp (fun y => φ y * (mol.tagEnergy X y + 1 / ‖pos X 0‖)) 2 volume) :
    e.realComponent φ (fun x =>
        (I + mol.tagEnergy (e.leaving x) (e.staying x)) • U x) X =
      (I - 1 / ‖pos X 0‖) • e.realComponent φ U X +
        ∫ y, (φ y * (mol.tagEnergy X y + 1 / ‖pos X 0‖)) • U (e.join X y) := by
  let α := I - 1 / ‖pos X 0‖
  let T := fun y : Config 2 => mol.tagEnergy X y + 1 / ‖pos X 0‖
  let V := fun y : Config 2 => U (e.join X y)
  have h1 : Integrable (fun y => α • (φ y • V y)) :=
    (L2Limit.integrable_smul hφ hU).smul α
  have h2 : Integrable (fun y => (φ y * T y) • V y) := L2Limit.integrable_smul hV hU
  unfold Division.realComponent
  simp only [e.leaving_join, e.staying_join]
  rw [← integral_smul, ← integral_add h1 h2]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [α, T, V]
  module

/-- The residual from the actual weak equation equals the sum of the
monopole-removed ionic integrals, with the identical neutral and ion. -/
theorem normalizedProjectedUpSource_eq {mol : Molecule} (hCharge : totalCharge mol = 3)
    (e : Division 3 1 2) (neutral : State mol 3) (w : Config 1 → ℝ)
    {ion : State mol 2} (hi : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1) :
    ∀ᵐ X : Config 1, 1 ≤ ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      normalizedProjectedUpSource e neutral ion w X =
        ∑ σ : Spins 2, (2 : ℝ) • ∫ y,
          ((ion.ψ σ y).re * (mol.tagEnergy X y + 1 / ‖pos X 0‖)) •
            normalizedUpGroundFiber e neutral w σ X y := by
  classical
  have hSlices : ∀ᵐ X : Config 1, ∀ σ : Spins 2,
      MemLp (fun y => neutral.ψ (e.joinSpin (fun _ => 0, σ)) (e.join X y)) 2 volume := by
    rw [ae_all_iff]
    intro σ
    exact ((neutral.hasH1Gradient (e.joinSpin (fun _ => 0, σ))).slice e).mono
      fun X hX => hX.memLp
  choose C _ hV using fun σ => ionMonopole_mulL2 hCharge hi hStrict σ
  filter_upwards [hSlices] with X hX
  intro hr hNuc
  let I := ion.energy - neutral.energy
  let α := I - 1 / ‖pos X 0‖
  let φ := fun σ : Spins 2 => fun y => (ion.ψ σ y).re
  let U := fun σ : Spins 2 => neutral.ψ (e.joinSpin (fun _ => 0, σ))
  let A := fun σ => e.realComponent (φ σ) (U σ) X
  let L := fun σ => ∫ y, (φ σ y * (mol.tagEnergy X y + 1 / ‖pos X 0‖)) • U σ (e.join X y)
  have hS (σ : Spins 2) :=
    realProjection_split (mol := mol) e X I
      (Complex.reCLM.comp_memLp' (ion.hasH1Gradient σ).memLp) (hX σ) (hV σ X hr hNuc).1
  change ∀ σ : Spins 2, e.realComponent (φ σ) (fun x =>
      (I + mol.tagEnergy (e.leaving x) (e.staying x)) • U σ x) X = α • A σ + L σ at hS
  unfold normalizedProjectedUpSource projectedUpGroundSource projectedUpGround
  change (w X)⁻¹ • ((Real.sqrt 3 : ℝ) • (∑ σ, (2 : ℝ) •
    e.realComponent (φ σ) (fun x =>
      (I + mol.tagEnergy (e.leaving x) (e.staying x)) • U σ x) X) -
      (2 * α) • (Real.sqrt 3 : ℝ) • (∑ σ, A σ)) = _
  simp only [hS, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hL : ∀ σ : Spins 2, (∫ y,
      ((ion.ψ σ y).re * (mol.tagEnergy X y + 1 / ‖pos X 0‖)) •
        normalizedUpGroundFiber e neutral w σ X y) = (Real.sqrt 3 / w X) • L σ := by
    intro σ
    dsimp only [L]
    rw [← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [normalizedUpGroundFiber, φ, U, smul_smul]
    rw [mul_comm]
  simp only [hL, ← Finset.smul_sum]
  rw [div_eq_mul_inv]
  module

/-- The actual normalized signed source is inverse-square if the sum of
the spin-resolved mass bounds on the same neutral fiber is bounded. -/
theorem normalizedProjectedUpSource_massBound {mol : Molecule} (hCharge : totalCharge mol = 3)
    (e : Division 3 1 2) (neutral : State mol 3) (w : Config 1 → ℝ)
    {ion : State mol 2} (hi : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1) :
    ∃ C : Spins 2 → ℝ, (∀ σ, 0 ≤ C σ) ∧
    ∀ᵐ X : Config 1, 1 ≤ ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      ‖normalizedProjectedUpSource e neutral ion w X‖ ≤
        (∑ σ : Spins 2, C σ * Real.sqrt
          (∫ y, ‖normalizedUpGroundFiber e neutral w σ X y‖ ^ 2)) / ‖pos X 0‖ ^ 2 := by
  classical
  choose C hC hB using fun σ => actualUpGroundFiberMonopole_massBound hCharge e neutral w hi hStrict σ
  have hAll := ae_all_iff.2 hB
  refine ⟨fun σ => 2 * C σ, fun σ => mul_nonneg (by norm_num) (hC σ), ?_⟩
  filter_upwards [normalizedProjectedUpSource_eq hCharge e neutral w hi hStrict, hAll]
    with X hEq hX
  intro hr hNuc
  rw [hEq hr hNuc]
  refine (norm_sum_le _ _).trans ?_
  rw [div_eq_mul_inv (∑ σ : Spins 2, 2 * C σ * Real.sqrt
    (∫ y, ‖normalizedUpGroundFiber e neutral w σ X y‖ ^ 2)), Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (hX σ hr hNuc) (by norm_num)).trans_eq (by ring)

end MolecularGround.Fractional.ReciprocalCrossing
