module

public import MolecularGround.Analysis.RayOperators

/-!
# The phase along the rays

The phase at the point `ξ / ε` differs from the one at the corresponding point of the ray without
displacement by a series that is divisible by `ε` (`exists_phase`).
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-- The derivation `∑ V_a ∂/∂η_a`. -/
def rayEuler : Derivation ℂ (MvPowerSeries (Option ι) PhaseRing)
    (MvPowerSeries (Option ι) PhaseRing) :=
  ∑ l, inclusion (constHom (R.V l)) • (pderiv (some l)).restrictScalars ℂ

theorem rayEuler_apply (F : MvPowerSeries (Option ι) PhaseRing) :
    R.rayEuler F = ∑ l, inclusion (constHom (R.V l)) * pderiv (some l) F :=
  sum_smul_derivation _ _ _

theorem rayEuler_pull (g : MvPowerSeries ι PhaseRing) : R.rayEuler (R.pull g) = 0 := by
  have h : R.rayEuler (R.pull g) = ∑ a, inclusion (∑ l, constHom (R.V l) *
      pderiv (some l) (R.ξ a)) * R.pull (pderiv a g) := by
    simp only [rayEuler_apply, pderiv_pull, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
  simp only [h, sum_V_pderiv_ξ, map_zero, zero_mul, Finset.sum_const_zero]

theorem rayEuler_constHom (f : MvPowerSeries ι ℂ) :
    R.rayEuler (inclusion (constHom f)) = inclusion (constHom (R.euler f)) := by
  simp only [rayEuler_apply, pderiv_inclusion, pderiv_some_constHom, ← sum_V_pderiv, map_sum,
    map_mul]

theorem rayEuler_ε : R.rayEuler (inclusion ε) = 0 := by
  simp only [rayEuler_apply, pderiv_inclusion, ε, pderiv_X_of_ne (Option.some_ne_none _).symm,
    map_zero, mul_zero, Finset.sum_const_zero]

/-- The derivative in the direction of the ray. -/
theorem sum_ϑ_grad {F : MvPowerSeries (Option ι) PhaseRing} (hF : R.rayEuler F = 0) :
    ∑ a, inclusion (constHom (R.ϑ a)) * R.grad a F = inclusion ε * scaleDeriv F := by
  let w : ι → MvPowerSeries (Option ι) ℂ := fun l => ∑ a, constHom (R.ϑ a) * R.jacobian⁻¹ a l
  have h1 : ∑ a, inclusion (constHom (R.ϑ a)) * R.grad a F = inclusion (ε * constHom R.r) *
      ∑ l, inclusion (w l) * pderiv (some l) F +
        inclusion (ε * ∑ a, constHom (R.ϑ a) * R.normal a) * scaleDeriv F := by
    simp only [w, grad_apply, normal, Finset.mul_sum, Finset.sum_mul, map_sum, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul]
      ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul]
      ring
  have h2 : ∑ l, inclusion (w l) * pderiv (some l) F = 0 := by
    refine (R.isUnit_ζ.map (inclusion (ι := Option ι))).mul_left_cancel ?_
    have h3 : inclusion R.ζ * ∑ l, inclusion (w l) * pderiv (some l) F =
        inclusion (constHom (C R.rate * R.r⁻¹)) * R.rayEuler F := by
      have h4 : ∀ l, inclusion R.ζ * inclusion (w l) = inclusion (constHom (C R.rate * R.r⁻¹)) *
          inclusion (constHom (R.V l)) := fun l => by
        rw [← map_mul, sum_ϑ_mul_inv, map_mul constHom, map_mul]
      simp only [Finset.mul_sum, ← mul_assoc, h4, rayEuler_apply]
    rw [h3, hF, mul_zero, mul_zero]
  rw [h1, h2, sum_ϑ_normal, mul_zero, zero_add, mul_one]

omit [DecidableEq ι] in
theorem scaleDeriv_ε : scaleDeriv (inclusion ε : MvPowerSeries (Option ι) PhaseRing) =
    -inclusion ε := by
  rw [scaleDeriv_inclusion, ε, pderiv_X_self, mul_one]

theorem grad_ε (a : ι) :
    R.grad a (inclusion ε) = -(inclusion (ε * R.normal a) * inclusion ε) := by
  have h := R.grad_eq (F := inclusion ε) (G := -inclusion ε) (p := fun _ => 0) (fun l => by
    simp only [pderiv_inclusion, ε, pderiv_X_of_ne (Option.some_ne_none _).symm,
      map_zero, mul_zero, Finset.sum_const_zero]) (by
    simp only [mul_zero, Finset.sum_const_zero, zero_add, scaleDeriv_ε]) a
  rw [h]
  ring

/-! ### The value at `ε = 0` -/

omit [DecidableEq ι] in
theorem atZero_inclusion (f : MvPowerSeries (Option ι) ℂ) :
    atZero (inclusion f) = inclusion (atZero f) := atZero_map _ f

theorem atZero_ξ (a : ι) : atZero (R.ξ a) = R.ϑ a := by
  rw [ξ, map_add, map_mul, atZero_constHom, ε, atZero_X, zero_mul, add_zero]

/-- The length of the point is the parameter of the ray up to an error of the second order. -/
theorem exists_length : ∃ q, R.pull (inclusion R.r) = inclusion R.ζ + inclusion ε ^ 2 * q := by
  have h1 : R.pull (inclusion R.r) * R.pull (inclusion R.r) = inclusion (R.ζ * R.ζ + ε * ε *
      constHom (∑ a, R.drift a * R.drift a)) := by
    rw [← sum_ξ_sq, ← map_mul, ← map_mul, ← R.r_sq]
    simp only [map_sum, map_mul, pull_V]
  have h2 : IsUnit (R.pull (inclusion R.r) + inclusion R.ζ) := by
    refine isUnit_iff_constantCoeff.2 ?_
    rw [map_add, pull, constantCoeff_substHom, constantCoeff_inclusion, constantCoeff_inclusion,
      R.r_zero, ζ, map_add, map_mul, ε, constantCoeff_X, zero_mul, add_zero, constantCoeff_C,
      ← map_add]
    exact (Ne.isUnit fun h => R.rate_ne (add_self_eq_zero.1 h)).map _
  obtain ⟨u, hu⟩ := h2.exists_right_inv
  refine ⟨u * inclusion (constHom (∑ a, R.drift a * R.drift a)), ?_⟩
  rw [map_add, map_mul, map_mul, map_mul] at h1
  linear_combination u * h1 - (R.pull (inclusion R.r) - inclusion R.ζ) * hu

/-- A homogeneous series of degree zero does not change at `ε = 0`. -/
theorem atZero_pull {f : MvPowerSeries ι ℂ} (hf : R.euler f = 0) :
    atZero (R.pull (inclusion f)) = inclusion f := by
  let φ : MvPowerSeries ι ℂ → MvPowerSeries ι PhaseRing := fun f => atZero (R.pull (inclusion f))
  have hφ : ∀ f g, φ (f * g) = φ f * φ g := fun f g => by simp only [φ, map_mul]
  have hr : φ R.r = inclusion (C R.rate) := by
    obtain ⟨q, hq⟩ := R.exists_length
    simp only [φ, hq, map_add, map_mul, map_pow, atZero_inclusion, ζ, ε, atZero_X, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, map_zero,
      ← constHom_C, atZero_constHom]
  -- the derivatives of the value at `ε = 0`
  have h1 : ∀ l f, R.euler f = 0 →
      pderiv l (φ f) = inclusion R.r⁻¹ * φ (R.r * pderiv l f) := fun l f hf => by
    have h2 : pderiv l (φ f) = ∑ a, inclusion (pderiv l (R.ϑ a)) * φ (pderiv a f) := by
      simp only [φ, pderiv_atZero, pderiv_pull, map_sum, map_mul, atZero_inclusion,
        pderiv_inclusion, ← atZero_ξ]
    have h3 : inclusion R.r * pderiv l (φ f) = inclusion (C R.rate) * φ (pderiv l f) -
        inclusion (R.V l * R.r⁻¹) * φ (R.euler f) := by
      have h4 : φ (R.euler f) = ∑ a, inclusion (R.ϑ a) * φ (pderiv a f) := by
        simp only [φ, euler_apply, map_sum, map_mul, pull_V, atZero_inclusion, atZero_ξ]
      rw [h2, h4, Finset.mul_sum, Finset.mul_sum]
      simp only [← mul_assoc, ← map_mul, r_mul_pderiv_ϑ, map_sub, apply_ite inclusion, map_zero,
        sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, mul_comm (R.ϑ _)]
    have h5 : inclusion R.r * inclusion R.r⁻¹ = 1 := by rw [← map_mul, r_mul_inv, map_one]
    have h6 : φ 0 = 0 := by simp only [φ, map_zero]
    rw [hf, h6, mul_zero, sub_zero] at h3
    rw [hφ, hr]
    linear_combination inclusion R.r⁻¹ * h3 - pderiv l (φ f) * h5
  have h2 : ∀ l f, R.euler f = 0 → R.euler (R.r * pderiv l f) = 0 := fun l f hf => by
    rw [Derivation.leibniz, euler_pderiv, hf, euler_r, map_zero, smul_eq_mul, smul_eq_mul]
    ring
  refine sub_eq_zero.1 (eq_zero_of_chain (ι := ι) (T := {f // R.euler f = 0})
    (D := fun a f => ⟨R.r * pderiv a f.1, h2 a f.1 f.2⟩)
    (c := fun l a => if a = l then inclusion R.r⁻¹ else 0)
    (u := fun f => φ f.1 - inclusion f.1) (fun f => ?_) (fun l f => ?_) ⟨f, hf⟩)
  · rw [map_sub, constantCoeff_atZero, pull, constantCoeff_substHom, sub_self]
  · have h5 : inclusion R.r⁻¹ * inclusion R.r = 1 := by
      rw [← map_mul, mul_comm, r_mul_inv, map_one]
    simp only [map_sub, h1 l f.1 f.2, pderiv_inclusion, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, map_mul]
    linear_combination inclusion (pderiv l f.1) * h5

/-! ### The difference of the phases -/

/-- The unit vector in the direction of the point. -/
def unit (a : ι) : MvPowerSeries ι ℂ := R.V a * R.r⁻¹

/-- `σ` is the phase at the point minus the phase on the ray without displacement. -/
def IsPhase (σ : MvPowerSeries (Option ι) PhaseRing) : Prop :=
  atZero σ = 0 ∧ inclusion ε * σ = inclusion (C R.rate) * (inclusion R.ζ -
    R.pull (inclusion R.r)) + inclusion ε * (R.pull (inclusion R.κ) - inclusion (constHom R.κ))

theorem exists_isPhase : ∃ σ, R.IsPhase σ := by
  obtain ⟨q, hq⟩ := R.exists_length
  refine ⟨R.pull (inclusion R.κ) - inclusion (constHom R.κ) - inclusion (C R.rate) *
    (inclusion ε * q), ?_, ?_⟩
  · have h : R.euler R.κ = 0 := (R.euler_apply _).trans R.radial_κ
    simp only [map_sub, map_mul, atZero_pull R h, atZero_inclusion, atZero_constHom, ε, atZero_X,
      map_zero, zero_mul, mul_zero, sub_self]
  · rw [hq]
    ring

variable {R}

theorem X_mul_cancel {σ S : Type*} [CommRing S] {i : σ} {F G : MvPowerSeries σ S}
    (h : X i * F = X i * G) : F = G := by
  have h1 : (X i : MvPowerSeries σ S) ∈ nonZeroDivisors _ := X_mem_nonZeroDivisors
  exact sub_eq_zero.1 (h1.1 _ (by rw [mul_sub, h, sub_self]))

omit [Fintype ι] [DecidableEq ι] in
theorem cancel_ε {F G : MvPowerSeries (Option ι) PhaseRing}
    (h : inclusion ε * F = inclusion ε * G) : F = G := by
  have h1 : inclusion ε = (X none : MvPowerSeries (Option ι) PhaseRing) := map_X _ _
  rw [h1] at h
  exact X_mul_cancel h

theorem derivation_C {σ : Type*} (d : Derivation ℂ (MvPowerSeries σ PhaseRing)
    (MvPowerSeries σ PhaseRing)) (c : ℂ) : d (inclusion (C c)) = 0 := by
  have h : (C c : MvPowerSeries σ ℂ) = algebraMap ℂ _ c := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h, AlgHom.commutes, Derivation.map_algebraMap]

theorem IsPhase.rayEuler {σ : MvPowerSeries (Option ι) PhaseRing} (h : R.IsPhase σ) :
    R.rayEuler σ = 0 := by
  have h1 := congrArg R.rayEuler h.2
  have h2 : R.euler R.κ = 0 := (R.euler_apply _).trans R.radial_κ
  have h3 : R.euler R.z₀ = 0 := (R.euler_apply _).trans R.radial_z₀
  have h4 : R.rayEuler (inclusion R.ζ) = 0 := by
    simp only [ζ, map_add, map_mul, Derivation.leibniz, derivation_C, rayEuler_ε, rayEuler_constHom,
      h3, map_zero, smul_zero, add_zero]
  simp only [Derivation.leibniz, map_add, map_sub, rayEuler_ε, rayEuler_pull, rayEuler_constHom, h2,
    h4, derivation_C, map_zero, smul_zero, sub_zero, add_zero] at h1
  exact cancel_ε (h1.trans (mul_zero _).symm)

variable (R) in
/-- The derivatives of the phase on the ray without displacement. -/
theorem grad_line (a : ι) : R.grad a (inclusion (C R.rate * R.ζ - ε * constHom R.κ)) =
    inclusion ε * inclusion (constHom (R.ϑ a)) - inclusion (ε * R.normal a) *
      inclusion (C R.rate * R.ζ - ε * constHom R.κ) := by
  rw [R.grad_eq (p := fun a => inclusion (constHom (R.ϑ a)))
    (G := -inclusion (C R.rate * R.ζ - ε * constHom R.κ)) (fun l => ?_) ?_]
  · ring
  · simp only [← map_mul, ← map_sum, scaleDeriv_inclusion, ← map_neg, ← map_add, sum_ϑ_sq]
    refine congrArg _ ?_
    simp only [ζ, map_sub, Derivation.leibniz, map_add, pderiv_C, pderiv_none_constHom, ε,
      pderiv_X_self, smul_eq_mul, map_mul, constHom_C]
    ring
  · simp only [← map_mul, ← map_sum, pderiv_inclusion]
    refine congrArg _ ?_
    simp only [mul_comm _ (constHom (R.ϑ _)), sum_ϑ_pderiv_ξ, ζ, map_sub, Derivation.leibniz,
      map_add, pderiv_C, pderiv_some_constHom, ε, pderiv_X_of_ne (Option.some_ne_none _).symm,
      smul_eq_mul, map_mul, constHom_C]
    ring

variable (R) in
theorem radialDer_inclusion (f : MvPowerSeries ι ℂ) :
    R.radialDer (inclusion f) = inclusion (R.euler f) := by
  simp only [radialDer, radialDeriv_apply, mapCoeff_inclusion, sub_zero, pderiv_inclusion,
    euler_apply, map_sum, map_mul]

theorem IsPhase.grad {σ : MvPowerSeries (Option ι) PhaseRing} (h : R.IsPhase σ) (a : ι) :
    R.grad a σ = inclusion (constHom (R.ϑ a)) - inclusion (C R.rate) *
      R.pull (inclusion (R.unit a)) + inclusion ε * R.pull (inclusion (pderiv a R.κ)) := by
  have h0 : inclusion ε * σ = inclusion (C R.rate * R.ζ - ε * constHom R.κ) - inclusion (C R.rate) *
      R.pull (inclusion R.r) + inclusion ε * R.pull (inclusion R.κ) := by
    rw [h.2, map_sub, map_mul, map_mul]
    ring
  have h1 := congrArg (R.grad a) h0
  have h2 : R.euler R.κ = 0 := (R.euler_apply _).trans R.radial_κ
  simp only [map_add, map_sub (R.grad a), Derivation.leibniz, grad_line, grad_ε, grad_pull,
    derivation_C, radialDer_inclusion, h2, euler_r, map_zero, pderiv_inclusion, pderiv_r,
    smul_eq_mul, mul_zero, sub_zero, add_zero] at h1
  refine cancel_ε ?_
  rw [unit]
  linear_combination h1 + inclusion (ε * R.normal a) * h0

end Rays

end MolecularGround
