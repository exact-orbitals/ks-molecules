module

public import MolecularGround.Analysis.Rays

/-!
# Derivatives in the coordinates of the rays

The partial derivatives in space, expressed in the coordinates `ε` and `η` of the rays (`grad`), act
on series `εⁱ g(ξ)` as they should (`grad_pull`).
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

theorem constantCoeff_inclusion {σ : Type*} (f : MvPowerSeries σ ℂ) :
    constantCoeff (inclusion f) = algebraMap ℂ PhaseRing (constantCoeff f) :=
  constantCoeff_map _ _

section Scale

variable {ι : Type*} [Fintype ι]

/-- The derivation `-ε ∂/∂ε + ∂/∂ℓ`. -/
def scaleDeriv : Derivation ℂ (MvPowerSeries (Option ι) PhaseRing)
    (MvPowerSeries (Option ι) PhaseRing) :=
  -radialDeriv (fun a => a.elim (X none) 0) PhaseRing.logDeriv

theorem scaleDeriv_apply (F : MvPowerSeries (Option ι) PhaseRing) :
    scaleDeriv F = mapCoeff PhaseRing.logDeriv.toLinearMap F - X none * pderiv none F := by
  change -radialDeriv _ _ F = _
  simp [radialDeriv_apply, Fintype.sum_option]

theorem scaleDeriv_inclusion (f : MvPowerSeries (Option ι) ℂ) :
    scaleDeriv (inclusion f) = -inclusion (Rays.ε * pderiv none f) := by
  rw [scaleDeriv_apply, mapCoeff_inclusion, pderiv_inclusion, map_mul, zero_sub, Rays.ε]
  exact congrArg (fun z => -(z * _)) (map_X _ _).symm

end Scale

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-- The series in the coordinates of the rays. -/
def pull : MvPowerSeries ι PhaseRing →+* MvPowerSeries (Option ι) PhaseRing :=
  substHom fun a => inclusion (R.ξ a)

/-- The partial derivatives in space, multiplied by the scale. -/
def grad (a : ι) : Derivation ℂ (MvPowerSeries (Option ι) PhaseRing)
    (MvPowerSeries (Option ι) PhaseRing) :=
  ∑ l, inclusion (ε * R.jacobian⁻¹ a l) • (inclusion (constHom R.r) •
    (pderiv (some l)).restrictScalars ℂ + inclusion (R.slope l) • scaleDeriv)

theorem grad_apply (a : ι) (F : MvPowerSeries (Option ι) PhaseRing) : R.grad a F =
    ∑ l, inclusion (ε * R.jacobian⁻¹ a l) * (inclusion (constHom R.r) * pderiv (some l) F +
      inclusion (R.slope l) * scaleDeriv F) :=
  sum_smul_derivation _ _ _

/-- The derivatives `p a` in space are found from the derivatives in the coordinates. -/
theorem grad_eq {F G : MvPowerSeries (Option ι) PhaseRing}
    {p : ι → MvPowerSeries (Option ι) PhaseRing}
    (h : ∀ l, pderiv (some l) F = ∑ a, inclusion (pderiv (some l) (R.ξ a)) * p a)
    (h' : scaleDeriv F = ∑ a, inclusion (constHom (R.ϑ a)) * p a + G) (a : ι) :
    R.grad a F = inclusion ε * p a + inclusion (ε * R.normal a) * G := by
  have h1 : ∀ l, inclusion (constHom R.r) * pderiv (some l) F +
      inclusion (R.slope l) * scaleDeriv F =
      ∑ b, inclusion (R.jacobian l b) * p b + inclusion (R.slope l) * G := fun l => by
    rw [h, h', mul_add, ← add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [jacobian_eq, map_add, map_mul, map_mul]
    ring
  have h2 : ∀ b, ∑ l, R.jacobian⁻¹ a l * R.jacobian l b = if a = b then 1 else 0 := fun b => by
    rw [← Matrix.mul_apply, inv_mul_jacobian, Matrix.one_apply]
  simp only [grad_apply, h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    have h3 : ∀ b, ∑ l, inclusion (ε * R.jacobian⁻¹ a l) * (inclusion (R.jacobian l b) * p b) =
        inclusion ε * (inclusion (if a = b then 1 else 0) * p b) := fun b => by
      rw [← h2, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul]; ring
    simp only [h3, apply_ite inclusion, map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [normal, Finset.mul_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, map_mul]; ring

theorem pderiv_pull (l : Option ι) (g : MvPowerSeries ι PhaseRing) :
    pderiv l (R.pull g) = ∑ a, inclusion (pderiv l (R.ξ a)) * R.pull (pderiv a g) :=
  (pderiv_substHom _ _ _).trans (Finset.sum_congr rfl fun a _ => by rw [pderiv_inclusion]; rfl)

theorem pull_V (a : ι) : R.pull (inclusion (R.V a)) = inclusion (R.ξ a) := by
  refine eq_of_pderiv_eq (fun l => ?_) ?_
  · rw [pderiv_pull, pderiv_inclusion]
    simp only [pderiv_inclusion, R.pderiv_V, apply_ite inclusion, map_one, map_zero,
      apply_ite R.pull, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [pull, constantCoeff_substHom, constantCoeff_inclusion, constantCoeff_inclusion, ξ, map_add,
      map_mul, ε, constantCoeff_X, zero_mul, add_zero, constHom, constantCoeff_substHom, ϑ,
      map_mul constantCoeff, map_mul constantCoeff, constantCoeff_C,
      constantCoeff_inv, R.r_zero, mul_right_comm, mul_inv_cancel₀ R.rate_ne, one_mul]

/-- The derivation that vanishes on the homogeneous series of degree zero without `ℓ`. -/
def radialDer : Derivation ℂ (MvPowerSeries ι PhaseRing) (MvPowerSeries ι PhaseRing) :=
  radialDeriv (fun a => inclusion (R.V a)) PhaseRing.logDeriv

theorem scaleDeriv_pull (g : MvPowerSeries ι PhaseRing) : scaleDeriv (R.pull g) =
    ∑ a, inclusion (constHom (R.ϑ a)) * R.pull (pderiv a g) - R.pull (R.radialDer g) := by
  have h1 : ∀ a, mapCoeff PhaseRing.logDeriv.toLinearMap (inclusion (R.ξ a)) = 0 := fun a =>
    mapCoeff_inclusion _
  have h2 : ∀ a, X none * inclusion (pderiv none (R.ξ a)) =
      inclusion (R.ξ a) - inclusion (constHom (R.ϑ a)) := fun a => by
    rw [pderiv_none_ξ, ξ, map_add, add_sub_cancel_left, map_mul]
    exact congrArg (· * _) (map_X _ _).symm
  rw [scaleDeriv_apply, pderiv_pull, radialDer, radialDeriv_apply, map_sub, map_sum]
  simp only [map_mul, pull_V, Finset.mul_sum, ← mul_assoc, h2, sub_mul, Finset.sum_sub_distrib]
  rw [pull, mapCoeff_substHom _ h1]
  ring

theorem grad_pull (a : ι) (g : MvPowerSeries ι PhaseRing) : R.grad a (R.pull g) =
    inclusion ε * R.pull (pderiv a g) -
      inclusion (ε * R.normal a) * R.pull (R.radialDer g) := by
  rw [R.grad_eq (fun l => R.pderiv_pull (some l) g) ((R.scaleDeriv_pull g).trans
    (sub_eq_add_neg _ _))]
  ring

end Rays

end MolecularGround
