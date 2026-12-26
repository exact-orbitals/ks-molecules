module

public import MolecularGround.Analysis.SmoothRing
public import MolecularGround.FormalSolutions
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The multipoles as polynomials

The part of degree `h` in `y` of `1/|x - y|` is a polynomial in `y` whose coefficients are
polynomials in `x` and `χ = 1/|x|`. The same polynomials are defined in every commutative ring that
contains `ℂ`.
-/

open MvPowerSeries TopologicalSpace
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

section Polynomial

variable {A A' : Type*} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A']

/-- The part of degree `h` in `y` of `1/|x - y|`, where `χ = 1/|x|`. The recursion is the one of the
Legendre polynomials. -/
def multipolePoly (χ : A) (x : Fin 3 → A) : ℕ → MvPolynomial (Fin 3) A
  | 0 => MvPolynomial.C χ
  | h + 1 => MvPolynomial.C (algebraMap ℂ A ((h : ℂ) + 1)⁻¹ * χ ^ 2) *
      (MvPolynomial.C (algebraMap ℂ A (2 * h + 1)) *
          (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) * multipolePoly χ x h -
        MvPolynomial.C (algebraMap ℂ A h) * (∑ i, MvPolynomial.X i ^ 2) *
          multipolePoly χ x (h - 1))

theorem map_multipolePoly (f : A →ₐ[ℂ] A') (χ : A) (x : Fin 3 → A) (h : ℕ) :
    (multipolePoly χ x h).map (f : A →+* A') = multipolePoly (f χ) (f ∘ x) h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => simp [multipolePoly]
    | succ h =>
      rw [multipolePoly, multipolePoly]
      simp only [map_mul, map_sub, map_sum, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
        ih h (by omega), ih (h - 1) (by omega), RingHom.coe_coe, AlgHom.commutes, Function.comp]

/-- The polynomial is homogeneous of degree `-(h + 1)` in `x`. -/
theorem multipolePoly_scale {c c' : A} (hc : c * c' = 1) (χ : A) (x : Fin 3 → A) (h : ℕ) :
    multipolePoly (c * χ) (fun i => c' * x i) h =
      MvPolynomial.C (c ^ (h + 1)) * multipolePoly χ x h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => rw [multipolePoly, multipolePoly, zero_add, pow_one, map_mul]
    | succ h =>
      have h1 : ∑ i, MvPolynomial.C (c' * x i) * MvPolynomial.X i =
          MvPolynomial.C c' * ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      have h2 : (MvPolynomial.C c * MvPolynomial.C c' : MvPolynomial (Fin 3) A) = 1 := by
        rw [← map_mul, hc, map_one]
      rw [multipolePoly, multipolePoly, h1, ih h (by omega), ih (h - 1) (by omega)]
      rcases h with _ | h
      · simp only [map_mul, map_pow, Nat.cast_zero, map_zero, zero_mul, sub_zero]
        linear_combination (MvPolynomial.C (algebraMap ℂ A (0 + 1)⁻¹) * MvPolynomial.C c ^ 2 *
          MvPolynomial.C χ ^ 2 * MvPolynomial.C (algebraMap ℂ A (2 * 0 + 1)) *
          (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) * multipolePoly χ x 0) * h2
      · simp only [map_mul, map_pow, Nat.add_sub_cancel]
        linear_combination (MvPolynomial.C (algebraMap ℂ A (((h + 1 : ℕ) : ℂ) + 1)⁻¹) *
          MvPolynomial.C c ^ (h + 3) * MvPolynomial.C χ ^ 2 *
          MvPolynomial.C (algebraMap ℂ A (2 * ((h + 1 : ℕ) : ℂ) + 1)) *
          (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) * multipolePoly χ x (h + 1)) * h2

/-! ### The tags -/

variable {k : ℕ}

/-- The part of degree `-(h + 1)` in `x` of the Coulomb energy of the tags at `x i`, as a polynomial
in the position of the electron that stays. Here `χ i = 1/|x i|` and `χ' i j = 1/|x i - x j|`. -/
def tagPoly (mol : Molecule) (χ : Fin k → A) (χ' : Fin k → Fin k → A) (x : Fin k → Fin 3 → A)
    (h : ℕ) : MvPolynomial (Fin 3) A :=
  ∑ i, (multipolePoly (χ i) (x i) h - MvPolynomial.C (∑ a, algebraMap ℂ A (mol.charge a) *
      MvPolynomial.eval (fun j => algebraMap ℂ A (mol.position a j))
        (multipolePoly (χ i) (x i) h))) +
    if h = 0 then MvPolynomial.C (∑ i, ∑ j, if i < j then χ' i j else 0) else 0

theorem map_tagPoly (mol : Molecule) (f : A →ₐ[ℂ] A') (χ : Fin k → A) (χ' : Fin k → Fin k → A)
    (x : Fin k → Fin 3 → A) (h : ℕ) :
    (tagPoly mol χ χ' x h).map (f : A →+* A') =
      tagPoly mol (fun i => f (χ i)) (fun i j => f (χ' i j)) (fun i j => f (x i j)) h := by
  have h1 : ∀ (i : Fin k) (y : Fin 3 → ℂ), f (MvPolynomial.eval (fun j => algebraMap ℂ A (y j))
      (multipolePoly (χ i) (x i) h)) = MvPolynomial.eval (fun j => algebraMap ℂ A' (y j))
        (multipolePoly (f (χ i)) (f ∘ x i) h) := fun i y => by
    rw [← map_multipolePoly, MvPolynomial.eval_map]
    refine (MvPolynomial.hom_eval₂ (multipolePoly (χ i) (x i) h) (RingHom.id A) (f : A →+* A')
      _).trans ?_
    congr 1
    exact funext fun j => f.commutes _
  simp only [tagPoly, map_add, map_sum, map_sub, map_mul, map_multipolePoly, MvPolynomial.map_C,
    RingHom.coe_coe, h1, AlgHom.commutes]
  congr 1
  split_ifs with h2
  · simp only [MvPolynomial.map_C, RingHom.coe_coe, map_sum, apply_ite f, map_zero]
  · exact map_zero _

theorem tagPoly_scale (mol : Molecule) {c c' : A} (hc : c * c' = 1) (χ : Fin k → A)
    (χ' : Fin k → Fin k → A) (x : Fin k → Fin 3 → A) (h : ℕ) :
    tagPoly mol (fun i => c * χ i) (fun i j => c * χ' i j) (fun i j => c' * x i j) h =
      MvPolynomial.C (c ^ (h + 1)) * tagPoly mol χ χ' x h := by
  have h1 : (if h = 0 then MvPolynomial.C (∑ i, ∑ j, if i < j then c * χ' i j else 0) else 0 :
      MvPolynomial (Fin 3) A) =
      MvPolynomial.C (c ^ (h + 1)) *
        if h = 0 then MvPolynomial.C (∑ i, ∑ j, if i < j then χ' i j else 0) else 0 := by
    split_ifs with h2
    · rw [h2, zero_add, pow_one, ← map_mul, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    · rw [mul_zero]
  rw [tagPoly, tagPoly, h1, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multipolePoly_scale hc, mul_sub, ← map_mul, Finset.mul_sum]
  simp only [map_mul, MvPolynomial.eval_C, mul_left_comm _ (c ^ (h + 1))]

end Polynomial

/-! ### The polynomials are the multipoles -/

/-- The derivatives of a real function in the ring of smooth functions. -/
theorem iterate_smoothDeriv_ofReal {U : Opens ℝ} {φ : ℝ → ℝ} (F : smoothRing U)
    (hF : ∀ s ∈ U, F.1 s = φ s) (n : ℕ) : ∀ s ∈ U,
    ((smoothDeriv (U := U) (1 : ℝ))^[n] F).1 s = (iteratedDeriv n φ s : ℝ) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    intro s hs
    have h1 : ((smoothDeriv (U := U) (1 : ℝ))^[n] F).1 =ᶠ[nhds s]
        fun s => ((iteratedDeriv n φ s : ℝ) : ℂ) := by
      filter_upwards [U.isOpen.mem_nhds hs] with s hs using ih s hs
    have h2 := (differentiableAt_of_mem ((smoothDeriv (1 : ℝ))^[n] F) hs).congr_of_eventuallyEq
      h1.symm
    have h3 : DifferentiableAt ℝ (iteratedDeriv n φ) s := by
      have := (Complex.reCLM.differentiableAt (x := ((iteratedDeriv n φ s : ℝ) : ℂ))).comp s h2
      exact this
    rw [Function.iterate_succ_apply', smoothDeriv_apply _ _ hs, h1.fderiv_eq, iteratedDeriv_succ]
    exact h3.hasDerivAt.ofReal_comp.deriv

/-- The function `f = g^{-1/2}` for a polynomial `g` of degree two. -/
theorem multipole_recursion {R : Type*} [CommRing R] {D : AddMonoid.End R}
    (hD : ∀ f g, D (f * g) = D f * g + f * D g) {f g : R} (hfg : f * f * g = 1)
    (hg : D (D (D g)) = 0) (n : ℕ) :
    2 * g * D^[n + 1] f + (2 * n + 1) * D g * D^[n] f + n ^ 2 * D (D g) * D^[n - 1] f = 0 := by
  let d : Derivation ℤ R R := Derivation.mk' D.toIntLinearMap fun f g => (hD f g).trans (by
    rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]
    rfl)
  change d (d (d g)) = 0 at hg
  change 2 * g * d^[n + 1] f + (2 * n + 1) * d g * d^[n] f + n ^ 2 * d (d g) * d^[n - 1] f = 0
  induction n with
  | zero =>
    have h := congrArg d hfg
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul] at h
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_zero]
    linear_combination (f * g) * h - (2 * g * d f + f * d g) * hfg
  | succ n ih =>
    have h := congrArg d ih
    have h2 : d 2 = 0 := d.map_natCast 2
    have h3 : (n : R) ^ 2 * d^[(n - 1).succ] f = n ^ 2 * d^[n] f := by
      rcases n with _ | n
      · simp
      · rfl
    simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast,
      Derivation.map_one_eq_zero, smul_eq_mul, map_add, map_zero, h2, hg, smul_zero, mul_zero,
      add_zero, ← Function.iterate_succ_apply'] at h
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination h - d (d g) * h3

theorem eval_multipolePoly {x : R3} (hx : x ≠ 0) (y : R3) (h : ℕ) :
    MvPolynomial.eval (fun i => (y i : ℂ))
      (multipolePoly ((1 / ‖x‖ : ℝ) : ℂ) (fun i => (x i : ℂ)) h) = multipole h x y := by
  classical
  let U : Opens ℝ := ⟨{s | x - s • y ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩
  have h0 : (0 : ℝ) ∈ U := show x - (0 : ℝ) • y ≠ 0 by rwa [zero_smul, sub_zero]
  let q : ℝ → ℝ := fun s => ‖x‖ ^ 2 - 2 * inner ℝ x y * s + ‖y‖ ^ 2 * s ^ 2
  have hq : ∀ s : ℝ, ‖x - s • y‖ ^ 2 = q s := fun s => by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hqc : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have hn : ∀ s ∈ (U : Set ℝ), ‖x - s • y‖ ≠ 0 := fun s hs => norm_ne_zero_iff.2 hs
  have hfc : ContDiffOn ℝ ∞ (fun s : ℝ => 1 / ‖x - s • y‖) U :=
    contDiffOn_const.div (ContDiffOn.norm ℝ (by fun_prop) fun s hs => hs) hn
  -- the two functions have the value one outside `U`
  let f : smoothRing U := ⟨fun s => if s ∈ U then ((1 / ‖x - s • y‖ : ℝ) : ℂ) else 1,
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hfc).congr fun s hs => ite_eq_left hs⟩
  let g : smoothRing U := ⟨fun s => if s ∈ U then ((q s : ℝ) : ℂ) else 1,
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hqc.contDiffOn).congr fun s hs => ite_eq_left hs⟩
  have hfs : ∀ s ∈ U, f.1 s = ((1 / ‖x - s • y‖ : ℝ) : ℂ) := fun s hs => ite_eq_left hs
  have hgs : ∀ s ∈ U, g.1 s = (q s : ℝ) := fun s hs => ite_eq_left hs
  let D : AddMonoid.End (smoothRing U) := smoothDeriv (1 : ℝ)
  have hfg : f * f * g = 1 := Subtype.ext (funext fun s => by
    change f.1 s * f.1 s * g.1 s = 1
    by_cases hs : s ∈ U
    · rw [hfs s hs, hgs s hs, ← hq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_one]
      have := hn s hs
      field_simp
    · simp only [f, g, ite_eq_right hs, mul_one])
  have hq1 : iteratedDeriv 1 q = fun s => -2 * inner ℝ x y + 2 * ‖y‖ ^ 2 * s := by
    rw [iteratedDeriv_one]
    refine deriv_eq fun s => ?_
    exact ((((hasDerivAt_id s).const_mul (2 * inner ℝ x y)).const_sub (‖x‖ ^ 2)).add
      ((hasDerivAt_pow 2 s).const_mul (‖y‖ ^ 2))).congr_deriv (by push_cast; ring)
  have hq2 : iteratedDeriv 2 q = fun _ => 2 * ‖y‖ ^ 2 := by
    rw [iteratedDeriv_succ, hq1]
    refine deriv_eq fun s => ?_
    exact (((hasDerivAt_id s).const_mul (2 * ‖y‖ ^ 2)).const_add (-2 * inner ℝ x y)).congr_deriv
      (mul_one _)
  have hq3 : iteratedDeriv 3 q = fun _ => 0 := by
    rw [iteratedDeriv_succ, hq2]
    exact deriv_eq fun s => hasDerivAt_const s _
  have hg : ∀ n, ∀ s ∈ U, (D^[n] g).1 s = (iteratedDeriv n q s : ℝ) :=
    iterate_smoothDeriv_ofReal g hgs
  have hf : ∀ n, ∀ s ∈ U,
      (D^[n] f).1 s = (iteratedDeriv n (fun s => 1 / ‖x - s • y‖) s : ℝ) :=
    iterate_smoothDeriv_ofReal f hfs
  have hg3 : D (D (D g)) = 0 := Subtype.ext (funext fun s => by
    by_cases hs : s ∈ U
    · exact (hg 3 s hs).trans (by rw [hq3, Complex.ofReal_zero]; rfl)
    · exact smoothDeriv_apply_of_notMem _ _ hs)
  -- the recursion at zero
  let ev : smoothRing U →+* ℂ := (valueAt (0 : ℝ)).toRingHom
  let a : ℕ → ℝ := fun n => iteratedDeriv n (fun s : ℝ => 1 / ‖x - s • y‖) 0
  have ha : ∀ n, 2 * ‖x‖ ^ 2 * a (n + 1) + (2 * n + 1) * (-2 * inner ℝ x y) * a n +
      n ^ 2 * (2 * ‖y‖ ^ 2) * a (n - 1) = 0 := fun n => by
    have h1 := congrArg ev (multipole_recursion (smoothDeriv_mul (1 : ℝ)) hfg hg3 n)
    have h2 : ∀ n, ev (D^[n] f) = (a n : ℂ) := fun n => hf n 0 h0
    have h3 : ev g = (‖x‖ ^ 2 : ℝ) := (hg 0 0 h0).trans (by simp [q])
    have h4 : ev (D g) = (-2 * inner ℝ x y : ℝ) :=
      (hg 1 0 h0).trans (by rw [hq1]; simp)
    have h5 : ev (D (D g)) = (2 * ‖y‖ ^ 2 : ℝ) :=
      (hg 2 0 h0).trans (by rw [hq2])
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_add, RingHom.map_mul,
      RingHom.map_pow, RingHom.map_one, RingHom.map_zero, map_natCast, map_ofNat, h2, h2, h2, h3,
      h4, h5] at h1
    exact_mod_cast h1
  have hx1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : inner ℝ x y = ∑ i, x i * y i := by
    simp [PiLp.inner_apply, mul_comm]
  have h2 : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  suffices ∀ h, MvPolynomial.eval (fun i => (y i : ℂ))
      (multipolePoly ((1 / ‖x‖ : ℝ) : ℂ) (fun i => (x i : ℂ)) h) = (a h / h.factorial : ℝ) from
    this h
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => simp [multipolePoly, a]
    | succ h =>
      rw [multipolePoly]
      simp only [map_mul, map_sub, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        ih h (by omega), ih (h - 1) (by omega), Algebra.algebraMap_self, RingHom.id_apply]
      have h3 := ha h
      rw [h1, h2] at h3
      have h4 : a (h + 1) = (1 / ‖x‖) ^ 2 * ((2 * h + 1) * (∑ i, x i * y i) * a h -
          h ^ 2 * (∑ i, y i ^ 2) * a (h - 1)) := by
        field_simp
        linear_combination h3 / 2
      have h5 : (h : ℝ) * (a (h - 1) / (h - 1).factorial) = h ^ 2 * a (h - 1) / h.factorial := by
        rcases h with _ | h
        · simp
        · rw [Nat.add_sub_cancel, Nat.factorial_succ]
          have := Nat.factorial_ne_zero h
          push_cast
          field_simp
      have h6 : a (h + 1) / (h + 1).factorial = ((h : ℝ) + 1)⁻¹ * (1 / ‖x‖) ^ 2 *
          ((2 * h + 1) * (∑ i, x i * y i) * (a h / h.factorial) -
            h * (∑ i, y i ^ 2) * (a (h - 1) / (h - 1).factorial)) := by
        rw [mul_right_comm (h : ℝ), h5, h4, Nat.factorial_succ]
        have := Nat.factorial_ne_zero h
        push_cast
        field_simp
      rw [h6]
      push_cast
      rfl

theorem eval_tagPoly (mol : Molecule) {k : ℕ} {X : Config k} (hX : ∀ i, pos X i ≠ 0) (y : R3)
    (h : ℕ) : MvPolynomial.eval (fun i => (y i : ℂ))
      (tagPoly mol (fun i => ((1 / ‖pos X i‖ : ℝ) : ℂ))
        (fun i j => ((1 / dist (pos X i) (pos X j) : ℝ) : ℂ)) (fun i j => (X (i, j) : ℂ)) h) =
      mol.tagMultipole h X fun _ : Fin 1 => y := by
  have h1 : ∀ i (z : R3), MvPolynomial.eval (fun i => (z i : ℂ))
      (multipolePoly ((1 / ‖pos X i‖ : ℝ) : ℂ) (fun j => (X (i, j) : ℂ)) h) =
        multipole h (pos X i) z := fun i z => eval_multipolePoly (hX i) z h
  simp only [tagPoly, map_add, map_sum, map_sub, MvPolynomial.eval_C, h1, Algebra.algebraMap_self,
    RingHom.id_apply, Molecule.tagMultipole, Finset.univ_unique, Finset.sum_singleton,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul]
  congr 1
  split_ifs with h2
  · simp only [map_sum, MvPolynomial.eval_C, Complex.ofReal_sum, apply_ite Complex.ofReal,
      Complex.ofReal_zero]
  · simp

end MolecularGround
