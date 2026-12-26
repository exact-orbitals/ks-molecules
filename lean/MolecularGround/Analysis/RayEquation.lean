module

public import MolecularGround.Analysis.RayPhase

/-!
# The kinetic part of the equation in the coordinates of the rays

After multiplication by the exponential function of the difference of the phases the kinetic part
of the equation of the tags has a derivative along the ray as its leading term (`exp_mul_kinetic`).
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

/-- The square of a derivative plus a function. -/
theorem sum_square {ι A : Type*} [Fintype ι] [CommRing A] {t g : ι → A → A}
    (hadd : ∀ a F G, t a (F + G) = t a F + t a G)
    (hmul : ∀ a f F, t a (f * F) = g a f * F + f * t a F) {z : A} (hz : ∀ a, g a z = 0)
    (c : ι → A) (F : A) :
    ∑ a, (z * t a (z * t a F + c a * F) + c a * (z * t a F + c a * F)) =
      z * z * ∑ a, t a (t a F) + z * (2 * ∑ a, c a * t a F + (∑ a, g a (c a)) * F) +
        (∑ a, c a * c a) * F := by
  simp only [hadd, hmul, hz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-- The derivatives in space of a series with the exponent `γ`. -/
def twist (γ : ℂ) (a : ι) (F : MvPowerSeries (Option ι) PhaseRing) :
    MvPowerSeries (Option ι) PhaseRing :=
  R.grad a F - inclusion (C γ * (ε * R.normal a)) * F

theorem twist_add (γ : ℂ) (a : ι) (F G : MvPowerSeries (Option ι) PhaseRing) :
    R.twist γ a (F + G) = R.twist γ a F + R.twist γ a G := by
  simp only [twist, map_add]
  ring

theorem twist_mul (γ : ℂ) (a : ι) (f F : MvPowerSeries (Option ι) PhaseRing) :
    R.twist γ a (f * F) = R.grad a f * F + f * R.twist γ a F := by
  simp only [twist, Derivation.leibniz, smul_eq_mul]
  ring

/-- The derivative along the ray. -/
theorem sum_ϑ_twist (γ : ℂ) {F : MvPowerSeries (Option ι) PhaseRing} (hF : R.rayEuler F = 0) :
    ∑ a, inclusion (constHom (R.ϑ a)) * R.twist γ a F =
      inclusion ε * (scaleDeriv F - inclusion (C γ) * F) := by
  have h : ∑ a, inclusion (constHom (R.ϑ a)) * R.twist γ a F =
      ∑ a, inclusion (constHom (R.ϑ a)) * R.grad a F -
        inclusion (C γ * ε * ∑ a, constHom (R.ϑ a) * R.normal a) * F := by
    simp only [twist, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h, sum_ϑ_grad R hF, sum_ϑ_normal, mul_one, map_mul]
  ring

theorem inclusion_C_mul {σ : Type*} (c : ℂ) (F : MvPowerSeries σ PhaseRing) :
    inclusion (C c) * F = c • F := by
  have h : (C c : MvPowerSeries σ ℂ) = algebraMap ℂ _ c := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h, AlgHom.commutes, ← Algebra.smul_def]

theorem pull_C (c : ℂ) : R.pull (inclusion (C c)) = inclusion (C c) := by
  have h : ∀ {σ : Type _}, inclusion (C c : MvPowerSeries σ ℂ) = C (algebraMap ℂ PhaseRing c) :=
    map_C _ _
  rw [h, h, pull, substHom_C]

/-- The derivatives in space of a term `εⁱ g(ξ)` whose exponent fits. -/
theorem twist_pull {γ : ℂ} {i : ℕ} {g : MvPowerSeries ι PhaseRing}
    (hg : R.radialDer g = -(γ + i) • g) (a : ι) :
    R.twist γ a (inclusion ε ^ i * R.pull g) = inclusion ε ^ (i + 1) * R.pull (pderiv a g) := by
  have h1 : R.radialDer g = -(inclusion (C (γ + i)) * g) := by
    rw [hg, neg_smul, inclusion_C_mul]
  have h2 : R.grad a (inclusion ε ^ i) =
      -(inclusion (C (i : ℂ) * (ε * R.normal a)) * inclusion ε ^ i) := by
    rw [Derivation.leibniz_pow, grad_ε]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
  rw [twist, Derivation.leibniz, h2, grad_pull, h1, map_neg, map_mul R.pull,
    pull_C, map_add C, map_add]
  simp only [smul_eq_mul, map_mul]
  ring

/-- The divergence of the direction of the rays. -/
def div : MvPowerSeries (Option ι) ℂ :=
  ∑ a, ∑ l, ε * R.jacobian⁻¹ a l * constHom (R.r * pderiv l (R.ϑ a))

theorem sum_grad_ϑ : ∑ a, R.grad a (inclusion (constHom (R.ϑ a))) = inclusion R.div := by
  simp only [div, map_sum, grad_apply, pderiv_inclusion, pderiv_some_constHom,
    scaleDeriv_inclusion, pderiv_none_constHom, mul_zero, map_zero, neg_zero, add_zero, map_mul]

theorem sum_grad_unit : ∑ a, R.grad a (R.pull (inclusion (R.unit a))) =
    inclusion (ε * C ((Fintype.card ι : ℂ) - 1)) * R.pull (inclusion R.r⁻¹) := by
  have h1 : ∀ a, R.euler (R.unit a) = 0 := fun a => by
    rw [unit, Derivation.leibniz, euler_V, euler_inv, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : ∑ a, pderiv a (R.unit a) = C ((Fintype.card ι : ℂ) - 1) * R.r⁻¹ := by
    have h3 : ∑ a, pderiv a (R.unit a) = Fintype.card ι • R.r⁻¹ + R.euler R.r⁻¹ := by
      simp only [unit, Derivation.leibniz, R.pderiv_V, ite_true, smul_eq_mul, mul_one,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, euler_apply]
      ring
    rw [h3, euler_inv, map_sub, map_natCast, map_one, nsmul_eq_mul]
    ring
  simp only [grad_pull, radialDer_inclusion, h1, map_zero, mul_zero, sub_zero, pderiv_inclusion,
    ← Finset.mul_sum, ← map_sum, h2]
  rw [map_mul, map_mul, map_mul, pull_C]
  ring

theorem sum_unit_sq : ∑ a, R.unit a * R.unit a = 1 := by
  have h : ∑ a, R.unit a * R.unit a = R.r⁻¹ * R.r⁻¹ * ∑ a, R.V a * R.V a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [unit]; ring
  rw [h, R.r_sq]
  linear_combination (R.r * R.r⁻¹ + 1) * R.r_mul_inv

/-! ### The change of the phase -/

/-- The number `λⁿ` as a series. -/
def lamC (n : ℤ) : MvPowerSeries (Option ι) PhaseRing := C (PhaseRing.lam n)

omit [Fintype ι] [DecidableEq ι] in
theorem lamC_mul (m n : ℤ) : (lamC m * lamC n : MvPowerSeries (Option ι) PhaseRing) =
    lamC (m + n) := by
  rw [lamC, lamC, ← map_mul, PhaseRing.lam_mul, lamC]

theorem mapCoeff_lam {σ : Type*} (n : ℤ) : mapCoeff PhaseRing.logDeriv.toLinearMap
    (C (PhaseRing.lam n) : MvPowerSeries σ PhaseRing) = 0 := by
  classical
  ext κ : 1
  rw [coeff_mapCoeff, coeff_C, map_zero]
  split_ifs
  exacts [PhaseRing.logDeriv_lam n, map_zero _]

theorem grad_lamC (a : ι) (n : ℤ) : R.grad a (lamC n) = 0 := by
  have h : mapCoeff PhaseRing.logDeriv.toLinearMap (lamC n : MvPowerSeries (Option ι) PhaseRing) =
    0 := mapCoeff_lam n
  have h1 : ∀ l, pderiv l (lamC n : MvPowerSeries (Option ι) PhaseRing) = 0 := fun l => pderiv_C
  simp only [grad_apply, scaleDeriv_apply, h, h1, mul_zero, sub_zero, add_zero,
    Finset.sum_const_zero]

theorem rayEuler_lamC (n : ℤ) : R.rayEuler (lamC n) = 0 := by
  have h1 : ∀ l, pderiv l (lamC n : MvPowerSeries (Option ι) PhaseRing) = 0 := fun l => pderiv_C
  simp only [rayEuler_apply, h1, mul_zero, Finset.sum_const_zero]

/-- The exponential function `E = e^{λσ}` of the difference of the phases. -/
theorem exists_exp_phase : ∃ E, atZero E = 1 ∧ R.rayEuler E = 0 ∧ ∀ a, R.grad a E = lamC 1 *
    (inclusion (constHom (R.ϑ a)) - inclusion (C R.rate) * R.pull (inclusion (R.unit a)) +
      inclusion ε * R.pull (inclusion (pderiv a R.κ))) * E := by
  obtain ⟨σ, hσ⟩ := R.exists_isPhase
  obtain ⟨E, h0, hE⟩ := exists_exp (lamC 1 * σ) (1 : PhaseRing)
  have h1 : atZero (lamC 1 * σ) = 0 := by rw [map_mul, hσ.1, mul_zero]
  have h2 : mapCoeff PhaseRing.logDeriv.toLinearMap E =
      mapCoeff PhaseRing.logDeriv.toLinearMap (lamC 1 * σ) * E := by
    refine mapCoeff_exp (toLinearMap_mul _) hE ?_
    rw [h0, ← constantCoeff_atZero, h1, map_zero, map_zero, zero_mul]
    exact PhaseRing.logDeriv.map_one_eq_zero
  refine ⟨E, ?_, ?_, fun a => ?_⟩
  · refine eq_of_pderiv_eq (fun l => ?_) (by rw [constantCoeff_atZero, h0, map_one])
    rw [pderiv_atZero, hE, map_mul, ← pderiv_atZero, h1, map_zero, zero_mul,
      Derivation.map_one_eq_zero]
  · have h3 : R.rayEuler E = R.rayEuler (lamC 1 * σ) * E := by
      simp only [rayEuler_apply, hE, Finset.sum_mul, mul_assoc]
    rw [h3, Derivation.leibniz, hσ.rayEuler, rayEuler_lamC, smul_zero, smul_zero, add_zero,
      zero_mul]
  · have h3 : R.grad a E = R.grad a (lamC 1 * σ) * E := by
      simp only [grad_apply, scaleDeriv_apply, h2, hE, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h3, Derivation.leibniz, hσ.grad, grad_lamC, smul_zero, add_zero, smul_eq_mul]

/-- The derivatives in space of a series with the exponent `γ` and the phase `κ`. -/
def phaseTwist (γ : ℂ) (a : ι) (F : MvPowerSeries (Option ι) PhaseRing) :
    MvPowerSeries (Option ι) PhaseRing :=
  R.twist γ a F + lamC 1 * (inclusion ε * R.pull (inclusion (pderiv a R.κ))) * F

/-- The kinetic part of the operator of the tags, terms with first derivatives. -/
def kineticFirst (γ : ℂ) (F : MvPowerSeries (Option ι) PhaseRing) :
    MvPowerSeries (Option ι) PhaseRing :=
  lamC (-1) * inclusion (C R.rate) * (∑ a, R.pull (inclusion (R.unit a)) * R.phaseTwist γ a F +
    inclusion (C (((Fintype.card ι : ℂ) - 1) / 2)) * (inclusion ε * R.pull (inclusion R.r⁻¹)) * F)

/-- The kinetic part of the operator of the tags, terms with second derivatives. -/
def kineticSecond (γ : ℂ) (F : MvPowerSeries (Option ι) PhaseRing) :
    MvPowerSeries (Option ι) PhaseRing :=
  lamC (-2) * inclusion (C (1 / 2)) * ∑ a, R.phaseTwist γ a (R.phaseTwist γ a F)

/-- The kinetic part after the change of the phase. -/
def rayKinetic (γ : ℂ) (F : MvPowerSeries (Option ι) PhaseRing) :
    MvPowerSeries (Option ι) PhaseRing :=
  lamC (-1) * (inclusion ε * (scaleDeriv F - inclusion (C γ) * F) +
    inclusion (C (1 / 2) * R.div) * F) -
  lamC (-2) * inclusion (C (1 / 2)) * ∑ a, R.twist γ a (R.twist γ a F)

theorem exp_mul_kinetic {γ : ℂ} {E F : MvPowerSeries (Option ι) PhaseRing}
    (hE : R.rayEuler E = 0) (hE' : ∀ a, R.grad a E = lamC 1 *
      (inclusion (constHom (R.ϑ a)) - inclusion (C R.rate) * R.pull (inclusion (R.unit a)) +
        inclusion ε * R.pull (inclusion (pderiv a R.κ))) * E) (hF : R.rayEuler F = 0) :
    E * (R.kineticFirst γ F - R.kineticSecond γ F) = R.rayKinetic γ (E * F) := by
  have hz : ∀ a, R.grad a (lamC (-1)) = 0 := fun a => R.grad_lamC a _
  have hl : lamC (-1) * lamC 1 = (1 : MvPowerSeries (Option ι) PhaseRing) := by
    rw [lamC_mul, neg_add_cancel, lamC, PhaseRing.lam_zero, map_one]
  have hl2 : lamC (-2) = (lamC (-1) * lamC (-1) : MvPowerSeries (Option ι) PhaseRing) := by
    rw [lamC_mul]; rfl
  -- both sides are sums of squares
  have h1 := sum_square (t := R.phaseTwist γ) (g := fun a => R.grad a) (fun a F G => by
      rw [phaseTwist, phaseTwist, phaseTwist, twist_add]; ring) (fun a f F => by
      rw [phaseTwist, phaseTwist, twist_mul]; ring) hz
    (fun a => -(inclusion (C R.rate) * R.pull (inclusion (R.unit a)))) F
  have h2 := sum_square (t := R.twist γ) (g := fun a => R.grad a) (R.twist_add γ) (R.twist_mul γ) hz
    (fun a => -inclusion (constHom (R.ϑ a))) (E * F)
  have h3 : ∀ a G, E * (lamC (-1) * R.phaseTwist γ a G +
      -(inclusion (C R.rate) * R.pull (inclusion (R.unit a))) * G) =
      lamC (-1) * R.twist γ a (E * G) + -inclusion (constHom (R.ϑ a)) * (E * G) := fun a G => by
    rw [phaseTwist, twist_mul, hE']
    linear_combination (-(inclusion (constHom (R.ϑ a)) - inclusion (C R.rate) *
      R.pull (inclusion (R.unit a))) * E * G) * hl
  have h4 := congrArg (E * ·) h1
  beta_reduce at h4
  rw [Finset.mul_sum] at h4
  simp only [h3] at h4
  rw [h2] at h4
  -- the values of the sums
  have h5 : ∑ a, -(inclusion (C R.rate) * R.pull (inclusion (R.unit a))) * R.phaseTwist γ a F =
      -inclusion (C R.rate) * ∑ a, R.pull (inclusion (R.unit a)) * R.phaseTwist γ a F := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h6 : ∑ a, R.grad a (-(inclusion (C R.rate) * R.pull (inclusion (R.unit a)))) =
      -inclusion (C R.rate) * (inclusion (ε * C ((Fintype.card ι : ℂ) - 1)) *
        R.pull (inclusion R.r⁻¹)) := by
    rw [← sum_grad_unit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_neg, Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]
    ring
  have h7 : ∑ a, -(inclusion (C R.rate) * R.pull (inclusion (R.unit a))) *
      -(inclusion (C R.rate) * R.pull (inclusion (R.unit a))) =
      inclusion (C R.rate) * inclusion (C R.rate) := by
    have h8 := congrArg (fun f => R.pull (inclusion f)) R.sum_unit_sq
    simp only [map_sum, map_mul, map_one] at h8
    rw [← mul_one (inclusion (C R.rate) * inclusion (C R.rate)), ← h8, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h8 : ∑ a, -inclusion (constHom (R.ϑ a)) * R.twist γ a (E * F) =
      -(inclusion ε * (scaleDeriv (E * F) - inclusion (C γ) * (E * F))) := by
    rw [← sum_ϑ_twist R γ (by rw [Derivation.leibniz, hE, hF, smul_zero, smul_zero, add_zero]),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h9 : ∑ a, R.grad a (-inclusion (constHom (R.ϑ a))) = -inclusion R.div := by
    rw [← sum_grad_ϑ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => map_neg _ _
  have h10 : ∑ a, -inclusion (constHom (R.ϑ a)) * -inclusion (constHom (R.ϑ a)) =
      inclusion (C R.rate) * inclusion (C R.rate) := by
    rw [← map_mul, ← constHom_C, ← map_mul, ← sum_ϑ_sq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_mul]; ring
  rw [h5, h6, h7, h8, h9, h10] at h4
  have h11 : 2 * inclusion (C (1 / 2)) = (1 : MvPowerSeries (Option ι) PhaseRing) := by
    have h12 := congrArg inclusion (two_mul_half (ι := Option ι))
    rwa [map_mul, map_one, map_ofNat] at h12
  have h12 : inclusion (C (((Fintype.card ι : ℂ) - 1) / 2)) =
      (inclusion (C ((Fintype.card ι : ℂ) - 1)) * inclusion (C (1 / 2)) :
        MvPowerSeries (Option ι) PhaseRing) := by
    rw [← map_mul, ← map_mul, div_eq_mul_one_div]
  rw [map_mul inclusion ε] at h4
  rw [kineticFirst, kineticSecond, rayKinetic, h12, hl2, map_mul inclusion (C (1 / 2))]
  linear_combination inclusion (C (1 / 2)) * h4 - lamC (-1) * (E * inclusion (C R.rate) *
    ∑ a, R.pull (inclusion (R.unit a)) * R.phaseTwist γ a F - inclusion ε *
      (scaleDeriv (E * F) - inclusion (C γ) * (E * F))) * h11

end Rays

end MolecularGround
