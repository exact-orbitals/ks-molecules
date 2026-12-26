module

public import MolecularGround.Analysis.FlatScalarAbsorption

/-!
# The Hessian of the weight

The Hessian of the exponent is the sum of a radial and an angular part.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

lemma flatRadial_smooth {D B N R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun y : E => flatRadial D B N R ‖y‖) {0}ᶜ := by
  let η : E → ℝ := fun _ => 0
  have hη : IsFlatAngularWeight η := ⟨contDiffOn_const,by simp [η],by simp [η]⟩
  have h := flatExponent_smooth hη (D := D) (B := B) (sigma := N/R) hR
  apply h.congr
  intro x hx
  unfold flatExponent flatRadial
  simp only [η,add_zero]
  rw [div_mul_cancel₀ N hR.ne']
  rfl

/-- The bilinear form of the Hessian of the radial part. -/
lemma flatRadialHessian {D B N R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ 0)
    (z w : E) :
    let r := ‖x‖
    let t := fun v : E => ⟪x,v⟫_ℝ/r
    fderiv ℝ (fderiv ℝ (fun y : E => flatRadial D B N R ‖y‖)) x z w =
      flatAccel B N R r*t z*t w + flatSpeed D B N R r*((⟪z,w⟫_ℝ-t z*t w)/r) := by
  dsimp only
  let A := fderiv ℝ (fderiv ℝ (fun y : E => flatRadial D B N R ‖y‖)) x
  let r := ‖x‖
  let t := fun v : E => ⟪x,v⟫_ℝ/r
  have hs : ContDiffAt ℝ 2 (fun y : E => flatRadial D B N R ‖y‖) x :=
    ((flatRadial_smooth hR).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have hsym : A z w = A w z := (hs.isSymmSndFDerivAt (by norm_num)).eq z w
  have hq (v : E) : A v v = flatAccel B N R r*(t v)^2 + flatSpeed D B N R r*((‖v‖^2-(t v)^2)/r) :=
    (flatRadialAlong hR hx v (D := D) (B := B) (N := N)).2
  have hzw := hq (z+w)
  have ht : t (z+w) = t z+t w := by simp only [t,inner_add_right]; ring
  simp only [map_add,add_apply,ht,norm_add_sq_real] at hzw
  rw [← hsym,hq z,hq w] at hzw
  change A z w = flatAccel B N R r*t z*t w+flatSpeed D B N R r*((⟪z,w⟫_ℝ-t z*t w)/r)
  linarith [show flatAccel B N R r*(t z+t w)^2 +
    flatSpeed D B N R r*((‖z‖^2+2*⟪z,w⟫_ℝ+‖w‖^2-(t z+t w)^2)/r) =
    (flatAccel B N R r*(t z)^2 + flatSpeed D B N R r*((‖z‖^2-(t z)^2)/r)) +
    (flatAccel B N R r*(t w)^2 + flatSpeed D B N R r*((‖w‖^2-(t w)^2)/r)) +
    2*(flatAccel B N R r*t z*t w+flatSpeed D B N R r*((⟪z,w⟫_ℝ-t z*t w)/r)) by ring]

end MolecularGround


namespace MolecularGround
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Away from the origin the Hessian of the exponent is the radial one minus the angular one. -/
lemma flatExponentHessian {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) (z w : E) :
    fderiv ℝ (fderiv ℝ (flatExponent D B sigma R η)) x z w =
      fderiv ℝ (fderiv ℝ (fun y : E => flatRadial D B (sigma*R) R ‖y‖)) x z w -
      (sigma*R)*fderiv ℝ (fderiv ℝ η) x z w := by
  let f := fun y : E => flatRadial D B (sigma*R) R ‖y‖
  have hf : ContDiffAt ℝ 2 f x := ((flatRadial_smooth hR).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have hg : ContDiffAt ℝ 2 η x := (hη.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have he : flatExponent D B sigma R η = fun y => f y - (sigma*R)*η y := by
    funext y
    unfold flatExponent f flatRadial flatTau
    ring
  have hder : (fderiv ℝ (flatExponent D B sigma R η)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y - (sigma*R) • fderiv ℝ η y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hfy := ((flatRadial_smooth hR (D := D) (B := B) (N := sigma*R)).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
    have hgy := (hη.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
    rw [he, fderiv_fun_sub hfy (hgy.const_mul _), fderiv_const_mul hgy]
  rw [hder.fderiv_eq]
  change fderiv ℝ (fun y => fderiv ℝ f y-((sigma*R) • fderiv ℝ η) y) x z w = _
  rw [fderiv_fun_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).const_smul _),
    fderiv_const_smul ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))]
  simp [f]

end MolecularGround

