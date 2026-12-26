module

public import MolecularGround.Analysis.FormalTaylor
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The ring of smooth functions on an open set

The functions with complex values that are smooth on an open set `U` form a ring. The derivatives
in the directions `w` are commuting derivations of this ring. They are zero outside `U`.
-/

open TopologicalSpace
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}

/-- The ring of the functions that are smooth on `U`. -/
def smoothRing (U : Opens E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f U}
  mul_mem' hf hg := ContDiffOn.mul hf hg
  add_mem' hf hg := ContDiffOn.add hf hg
  algebraMap_mem' _ := contDiffOn_const

theorem contDiffOn_smoothDeriv {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) (w : E) :
    ContDiffOn ℝ ∞ ((U : Set E).indicator fun x => fderiv ℝ f x w) U :=
  ((hf.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const).congr fun x hx =>
    Set.indicator_of_mem hx _

theorem differentiableAt_of_mem (f : smoothRing U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ f.1 x :=
  (f.2.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

/-- The derivative in the direction `w`. -/
def smoothDeriv (w : E) : AddMonoid.End (smoothRing U) where
  toFun f := ⟨_, contDiffOn_smoothDeriv f.2 w⟩
  map_zero' := Subtype.ext (funext fun x => by simp [Set.indicator])
  map_add' f g := Subtype.ext (funext fun x => by
    by_cases hx : x ∈ U
    · simp [Set.indicator, hx,
        fderiv_add (differentiableAt_of_mem f hx) (differentiableAt_of_mem g hx)]
    · simp [Set.indicator, hx])

theorem smoothDeriv_apply (w : E) (f : smoothRing U) {x : E} (hx : x ∈ U) :
    (smoothDeriv w f).1 x = fderiv ℝ f.1 x w :=
  Set.indicator_of_mem hx fun x => fderiv ℝ f.1 x w

theorem smoothDeriv_apply_of_notMem (w : E) (f : smoothRing U) {x : E} (hx : x ∉ U) :
    (smoothDeriv w f).1 x = 0 :=
  Set.indicator_of_notMem hx fun x => fderiv ℝ f.1 x w

theorem smoothDeriv_mul (w : E) (f g : smoothRing U) :
    smoothDeriv w (f * g) = smoothDeriv w f * g + f * smoothDeriv w g := by
  refine Subtype.ext (funext fun x => ?_)
  change (smoothDeriv w (f * g)).1 x = (smoothDeriv w f).1 x * g.1 x + f.1 x * (smoothDeriv w g).1 x
  by_cases hx : x ∈ U
  · rw [smoothDeriv_apply _ _ hx, smoothDeriv_apply _ _ hx, smoothDeriv_apply _ _ hx]
    change fderiv ℝ (f.1 * g.1) x w = _
    rw [fderiv_mul (differentiableAt_of_mem f hx) (differentiableAt_of_mem g hx)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [smoothDeriv_apply_of_notMem _ _ hx, zero_mul, mul_zero, add_zero]

theorem smoothDeriv_smoothDeriv_apply (w w' : E) (f : smoothRing U) {x : E} (hx : x ∈ U) :
    (smoothDeriv w (smoothDeriv w' f)).1 x = fderiv ℝ (fderiv ℝ f.1) x w w' := by
  rw [smoothDeriv_apply _ _ hx]
  have h1 : (smoothDeriv w' f).1 =ᶠ[nhds x] fun x => fderiv ℝ f.1 x w' := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using smoothDeriv_apply _ _ hy
  have h2 : DifferentiableAt ℝ (fderiv ℝ f.1) x :=
    ((f.2.contDiffAt (U.isOpen.mem_nhds hx)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  rw [h1.fderiv_eq, fderiv_clm_apply h2 (differentiableAt_const _)]
  simp

theorem commute_smoothDeriv (w w' : E) :
    Commute (smoothDeriv w : AddMonoid.End (smoothRing U)) (smoothDeriv w') := by
  refine AddMonoidHom.ext fun f => Subtype.ext (funext fun x => ?_)
  change (smoothDeriv w (smoothDeriv w' f)).1 x = (smoothDeriv w' (smoothDeriv w f)).1 x
  by_cases hx : x ∈ U
  · rw [smoothDeriv_smoothDeriv_apply _ _ _ hx, smoothDeriv_smoothDeriv_apply _ _ _ hx]
    exact ((f.2.contDiffAt (U.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq _ _
  · rw [smoothDeriv_apply_of_notMem _ _ hx, smoothDeriv_apply_of_notMem _ _ hx]

/-- The exponential function of a smooth function. -/
def expOf (f : smoothRing U) : smoothRing U := ⟨fun x => Complex.exp (f.1 x), ContDiffOn.cexp f.2⟩

theorem smoothDeriv_expOf (w : E) (f : smoothRing U) :
    smoothDeriv w (expOf f) = smoothDeriv w f * expOf f := by
  refine Subtype.ext (funext fun x => ?_)
  change (smoothDeriv w (expOf f)).1 x = (smoothDeriv w f).1 x * Complex.exp (f.1 x)
  by_cases hx : x ∈ U
  · rw [smoothDeriv_apply _ _ hx, smoothDeriv_apply _ _ hx]
    change fderiv ℝ (fun x => Complex.exp (f.1 x)) x w = _
    rw [(differentiableAt_of_mem f hx).hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul, mul_comm]
  · rw [smoothDeriv_apply_of_notMem _ _ hx, smoothDeriv_apply_of_notMem _ _ hx, zero_mul]

/-- The value at the point `x`. -/
def valueAt (x : E) : smoothRing U →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : E => ℂ) x).comp (smoothRing U).val

theorem smoothDeriv_algebraMap (w : E) (c : ℂ) :
    smoothDeriv w (algebraMap ℂ (smoothRing U) c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ U
  · rw [smoothDeriv_apply _ _ hx]
    change fderiv ℝ (fun _ => c) x w = 0
    simp
  · exact smoothDeriv_apply_of_notMem _ _ hx

/-! ### Taylor series -/

section Taylor

variable {ι : Type*} [Fintype ι] (w : ι → E) (x₀ : E)

/-- The Taylor series at `x₀` in the coordinates `u` of `x₀ + ∑ u_a w_a`. -/
def taylorAt : smoothRing U →ₐ[ℂ] MvPowerSeries ι ℂ :=
  { taylorHom (D := fun a => smoothDeriv (w a)) (fun _ _ => commute_smoothDeriv _ _)
      (valueAt (U := U) x₀).toRingHom fun a => smoothDeriv_mul (w a) with
    commutes' := fun c => taylorHom_eq_C fun a => smoothDeriv_algebraMap (w a) c }

variable {w x₀}

theorem constantCoeff_taylorAt (f : smoothRing U) :
    MvPowerSeries.constantCoeff (taylorAt w x₀ f) = f.1 x₀ :=
  constantCoeff_taylorHom (hm := fun a => smoothDeriv_mul (w a)) f

theorem pderiv_taylorAt (f : smoothRing U) (a : ι) :
    MvPowerSeries.pderiv a (taylorAt w x₀ f) = taylorAt w x₀ (smoothDeriv (w a) f) :=
  pderiv_taylorHom (hm := fun a => smoothDeriv_mul (w a)) f a

/-- The Taylor series depends only on the values in `U`. -/
theorem taylorAt_congr (hx : x₀ ∈ U) {f g : smoothRing U} (h : ∀ x ∈ U, f.1 x = g.1 x) :
    taylorAt w x₀ f = taylorAt w x₀ g := by
  refine sub_eq_zero.1 (eq_zero_of_pderiv_mem
    (N := {u | ∃ f : smoothRing U, (∀ x ∈ U, f.1 x = 0) ∧ u = taylorAt w x₀ f}) ?_ ?_
    ⟨f - g, fun x hx => sub_eq_zero.2 (h x hx), (map_sub _ _ _).symm⟩)
  · rintro _ ⟨f, hf, rfl⟩
    rw [constantCoeff_taylorAt, hf _ hx]
  · rintro _ ⟨f, hf, rfl⟩ a
    refine ⟨smoothDeriv (w a) f, fun x hx => ?_, pderiv_taylorAt f a⟩
    have h1 : f.1 =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using hf y hy
    rw [smoothDeriv_apply _ _ hx, h1.fderiv_eq]
    simp

end Taylor

end MolecularGround
