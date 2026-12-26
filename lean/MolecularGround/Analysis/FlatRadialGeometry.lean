module

public import MolecularGround.Analysis.RadialWeight
public import MolecularGround.Analysis.FlatPointwise

/-!
# The radial and the angular part of the weight

The derivatives of the radial part of the exponent, and Euler's identities for an angular function
of degree zero.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround

/-- The function `(R / r)^{1/4}` in the exponent. -/
def flatTau (R r : ℝ) : ℝ := (R/r) ^ (1/4:ℝ)

def flatB (B N R r : ℝ) : ℝ := B+N*flatTau R r/4

def flatRadial (D B N R r : ℝ) : ℝ := D*r+B*Real.log (r/R)-N*flatTau R r

def flatSpeed (D B N R r : ℝ) : ℝ := D+flatB B N R r/r

def flatAccel (B N R r : ℝ) : ℝ := -(B+5*N*flatTau R r/16)/r^2

lemma flatTau_deriv {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (flatTau R) (-(flatTau R r)/(4*r)) r := by
  have h := ((hasDerivAt_const r R).div (hasDerivAt_id r) hr.ne').rpow_const (Or.inl (div_ne_zero hR.ne' hr.ne')) (p := (1/4:ℝ))
  unfold flatTau
  convert h using 1
  · funext x; rfl
  · simp only [id_eq,Pi.div_apply]
    rw [Real.rpow_sub_one (div_ne_zero hR.ne' hr.ne')]
    field_simp
    ring

lemma flatRadial_deriv {D B N R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (flatRadial D B N R) (flatSpeed D B N R r) r := by
  have h := (((hasDerivAt_id r).const_mul D).add (((hasDerivAt_id r).div_const R).log (div_ne_zero hr.ne' hR.ne') |>.const_mul B)).sub
    ((flatTau_deriv hR hr).const_mul N)
  unfold flatRadial flatSpeed flatB
  convert h using 1
  · funext x; rfl
  · simp only [id_eq]
    field_simp
    ring

lemma flatSpeed_deriv {D B N R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (flatSpeed D B N R) (flatAccel B N R r) r := by
  have hb := (((flatTau_deriv hR hr).const_mul N).div_const 4).const_add B
  have hh := (hb.div (hasDerivAt_id r) hr.ne').const_add D
  unfold flatSpeed flatAccel flatB
  convert hh using 1
  · funext x; rfl
  · simp only [id_eq]
    field_simp
    ring

lemma flatAccel_lower {B N R r : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N) (hR : 0 < R) (hr : 0 < r) :
    -(5/4:ℝ)*flatB B N R r/r^2 ≤ flatAccel B N R r := by
  unfold flatAccel flatB flatTau
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  have h := mul_nonneg hN (Real.rpow_nonneg (div_nonneg hR.le hr.le) (1/4:ℝ))
  linarith

lemma flatTau_le_one {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) : flatTau R r ≤ 1 := by
  unfold flatTau
  have h0 : 0 < r := hR.trans_le hr
  have h := Real.rpow_le_rpow (div_nonneg hR.le h0.le) (show R/r ≤ 1 from (div_le_iff₀ h0).2 (by simpa only [one_mul] using hr)) (by norm_num : 0 ≤ (1/4:ℝ))
  simpa only [Real.one_rpow] using h

/-- The inequality `N² / r ≤ 4 σ b` for `N = σR`. -/
lemma flatN_sq_div_le {B sigma R r : ℝ} (hB : 0 ≤ B) (hσ : 0 ≤ sigma) (hR : 0 < R) (hr : R ≤ r) :
    (sigma*R)^2/r ≤ 4*sigma*flatB B (sigma*R) R r := by
  have hr0 := hR.trans_le hr
  have hq : R/r ≤ flatTau R r := by
    unfold flatTau
    conv_lhs => rw [← Real.rpow_one (R/r)]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (show R/r ≤ 1 from (div_le_iff₀ hr0).2 (by simpa only [one_mul] using hr)) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ sigma^2*R)
  unfold flatB
  calc (sigma*R)^2/r = (sigma^2*R)*(R/r) := by ring
    _ ≤ sigma^2*R*flatTau R r := hh
    _ ≤ _ := by nlinarith [mul_nonneg hσ hB]

end MolecularGround

namespace MolecularGround
open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
variable {ι : Type*} [Fintype ι]

/-- The derivative of the order `k` of a function of degree zero is at most a multiple of `r⁻ᵏ`. -/
lemma flatAngular_derivative_bound {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    (j : ℕ) (hj : j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ 0, ‖iteratedFDeriv ℝ j η x‖ ≤ C*‖x‖ ^ (-(j:ℝ)) := by
  obtain ⟨C,hC,h⟩ := exists_norm_iteratedFDeriv_le (d := 0) (c := fun _ => 0) hη.smooth
    (fun t ht x hx => by simp [hη.homogeneous t ht x hx]) hj
  exact ⟨C,hC,fun x hx => by simpa only [zero_sub] using h x hx⟩

/-- Euler's identity for a function of degree zero. -/
lemma flatAngular_euler {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : fderiv ℝ η x x = 0 := by
  have hdiff := (hη.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hscale : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hdiff' : DifferentiableAt ℝ η ((1:ℝ) • x) := by simpa using hdiff
  have h := hdiff'.hasFDerivAt.comp_hasDerivAt 1 hscale
  have h' : HasDerivAt (fun t : ℝ => η (t • x)) (fderiv ℝ η x x) 1 := by
    change HasDerivAt (η ∘ fun t : ℝ => t • x) (fderiv ℝ η x x) 1
    simpa only [one_smul] using h
  have heq : (fun t : ℝ => η (t • x)) =ᶠ[𝓝 1] (fun _ => η x) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact hη.homogeneous t ht x hx
  have hc : HasDerivAt (fun t : ℝ => η (t • x)) 0 1 := (hasDerivAt_const 1 (η x)).congr_of_eventuallyEq heq
  exact h'.unique hc

/-- The derivative of Euler's identity: the Hessian of a function of degree zero, evaluated on the
radius. -/
lemma flatAngular_hessian_radial {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ η) x z x = -fderiv ℝ η x z := by
  have hη2 : ContDiffAt ℝ 2 η x := (hη.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ η) x := (hη2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have heq : (fun y => fderiv ℝ η y y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact flatAngular_euler hη hy
  have he : fderiv ℝ (fun y => fderiv ℝ η y y) x z = 0 := by rw [heq.fderiv_eq]; simp
  change fderiv ℝ (fun y => (fderiv ℝ η y) (id y)) x z = 0 at he
  rw [fderiv_clm_apply hd (differentiableAt_id)] at he
  simp only [add_apply,ContinuousLinearMap.comp_apply,fderiv_id,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,id_eq] at he
  linarith

lemma flatAngular_hessian_radial' {η : EuclideanSpace ℝ ι → ℝ} (hη : IsFlatAngularWeight η)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ η) x x z = -fderiv ℝ η x z := by
  have hη2 : ContDiffAt ℝ 2 η x := (hη.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  rw [(hη2.isSymmSndFDerivAt (by norm_num)).eq]
  exact flatAngular_hessian_radial hη hx z

/-- The gradient and the second derivative of the radial part of `F`. -/
lemma flatRadialAlong {D B N R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0)
    (z : EuclideanSpace ℝ ι) :
    let r := ‖x‖
    let t := ⟪x,z⟫_ℝ/r
    fderiv ℝ (fun y => flatRadial D B N R ‖y‖) x z = flatSpeed D B N R r*t ∧
    secondAlong (fun y => flatRadial D B N R ‖y‖) x z = flatAccel B N R r*t^2+
      flatSpeed D B N R r*((‖z‖^2-t^2)/r) := by
  have hr := norm_pos_iff.2 hx
  have hn : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => ‖y‖) x := contDiffAt_norm ℝ hx
  have hd := hn.differentiableAt (by simp)
  have h1 := (flatRadial_deriv hR hr (D := D) (B := B) (N := N)).comp_hasFDerivAt x hd.hasFDerivAt
  constructor
  · change fderiv ℝ (flatRadial D B N R ∘ norm) x z = _
    rw [h1.fderiv]
    rw [smul_apply,fderiv_norm_apply hx,smul_eq_mul]
  · have he := secondAlong_comp hn
      ((show ∀ᶠ r in 𝓝 ‖x‖, 0 < r from Ioi_mem_nhds hr).mono fun r hr => flatRadial_deriv hR hr (D := D) (B := B) (N := N))
      (flatSpeed_deriv hR hr (D := D) (B := B) (N := N)) z
    rw [fderiv_norm_apply hx,secondAlong_norm hx] at he
    exact he

end MolecularGround
