module
public import MolecularGround.Analysis.ScalarNormalizedAngular
open Filter Topology
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

def angularVector (i j : ι) (x : E) : E :=
  x i • EuclideanSpace.single j 1 - x j • EuclideanSpace.single i 1

lemma angularRotation_eq_fderiv (i j : ι) (f : E → H) (x : E) :
    angularRotation i j f x = fderiv ℝ f x (angularVector i j x) := by
  simp [angularRotation,angularVector,partialDeriv,map_sub,map_smul]

lemma angularVector_smul (i j : ι) (r : ℝ) (x : E) :
    angularVector i j (r • x) = r • angularVector i j x := by
  unfold angularVector
  simp only [PiLp.smul_apply,smul_eq_mul,smul_sub,smul_smul]

def scalarSpherePoint (r : ℝ) (x : E) : E := (r/‖x‖) • x

lemma scalarSpherePoint_rotation (r : ℝ) {x : E} (hx : x ≠ 0) (i j : ι) :
    fderiv ℝ (scalarSpherePoint r) x (angularVector i j x) =
      angularVector i j (scalarSpherePoint r x) := by
  have hn : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x).differentiableAt (by norm_num)
  have hinv := hn.inv (norm_ne_zero_iff.2 hx)
  have hscalar : DifferentiableAt ℝ (fun y : E => r/‖y‖) x :=
    by simpa [div_eq_mul_inv] using (hn.inv (norm_ne_zero_iff.2 hx)).const_mul r
  have hzero : fderiv ℝ (fun y : E => ‖y‖) x (angularVector i j x) = 0 := by
    rw [← angularRotation_eq_fderiv,angularRotation_norm_at hx]
  unfold scalarSpherePoint
  rw [angularVector_smul]
  change fderiv ℝ (fun y => (r/‖y‖) • id y) x (angularVector i j x) = _
  rw [fderiv_fun_smul hscalar differentiableAt_id]
  simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,fderiv_id]
  have hzero' : fderiv ℝ (fun y : E => r/‖y‖) x (angularVector i j x) = 0 := by
    simp only [div_eq_mul_inv]
    change fderiv ℝ (fun y : E => r * ((fun z : E => ‖z‖)⁻¹) y) x (angularVector i j x) = 0
    rw [fderiv_fun_mul (differentiableAt_const r : DifferentiableAt ℝ (fun _ : E => r) x) hinv]
    have hd := (hasDerivAt_inv (norm_ne_zero_iff.2 hx)).comp_hasFDerivAt x hn.hasFDerivAt
    have hh : fderiv ℝ ((fun y : E => ‖y‖)⁻¹) x (angularVector i j x) = 0 := by
      change fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ (fun y : E => ‖y‖)) x _ = 0
      rw [hd.fderiv,smul_apply,hzero,smul_zero]
    simp [hh]
  simp [hzero']

lemma scalarSphereSlice_rotation (r : ℝ) {f : E → H} {x : E} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f (scalarSpherePoint r x)) (i j : ι) :
    angularRotation i j (fun y => f (scalarSpherePoint r y)) x =
      angularRotation i j f (scalarSpherePoint r x) := by
  have hn : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x).differentiableAt (by norm_num)
  have hscalar : DifferentiableAt ℝ (fun y : E => r/‖y‖) x :=
    by simpa [div_eq_mul_inv] using (hn.inv (norm_ne_zero_iff.2 hx)).const_mul r
  have hp : DifferentiableAt ℝ (scalarSpherePoint r) x := hscalar.smul differentiableAt_id
  rw [angularRotation_eq_fderiv,angularRotation_eq_fderiv]
  change fderiv ℝ (f ∘ scalarSpherePoint r) x _ = _
  rw [fderiv_comp x hf hp,ContinuousLinearMap.comp_apply,scalarSpherePoint_rotation r hx]
end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma scalarSpherePoint_smooth (r : ℝ) :
    ContDiffOn ℝ ∞ (scalarSpherePoint (ι := ι) r) ({0}ᶜ : Set E) := by
  unfold scalarSpherePoint
  have hn : ContDiffOn ℝ ∞ (fun y : E => ‖y‖) ({0}ᶜ : Set E) := contDiffOn_norm
  have hi : ContDiffOn ℝ ∞ (fun y : E => ‖y‖⁻¹) ({0}ᶜ : Set E) :=
    hn.inv fun y hy => norm_ne_zero_iff.2 hy
  have hscalar : ContDiffOn ℝ ∞ (fun y : E => r/‖y‖) ({0}ᶜ : Set E) := by
    simpa only [div_eq_mul_inv] using (contDiffOn_const (c := r)).mul hi
  exact hscalar.smul (contDiffOn_id : ContDiffOn ℝ ∞ (fun y : E=>y) ({0}ᶜ : Set E))

lemma scalarSphereSlice_rotation_local {U : Set E} (hU : IsOpen U) {r : ℝ}
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ≠ 0)
    (hpx : scalarSpherePoint r x ∈ U) (i j : ι) :
    angularRotation i j (fun y => f (scalarSpherePoint r y)) x =
      angularRotation i j f (scalarSpherePoint r x) :=
  scalarSphereSlice_rotation r hx ((hf.contDiffAt (hU.mem_nhds hpx)).differentiableAt (by simp)) i j

lemma scalarSphereSlice_rotation_twice {U : Set E} (hU : IsOpen U) {r : ℝ}
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ≠ 0)
    (hpx : scalarSpherePoint r x ∈ U) (i j k l : ι) :
    angularRotation i j (angularRotation k l (fun y => f (scalarSpherePoint r y))) x =
      angularRotation i j (angularRotation k l f) (scalarSpherePoint r x) := by
  have hpcont : ContinuousAt (scalarSpherePoint (ι := ι) r) x :=
    (scalarSpherePoint_smooth r).continuousOn.continuousAt ((isOpen_compl_singleton : IsOpen ({0}ᶜ : Set E)).mem_nhds hx)
  have hnear : ∀ᶠ y in 𝓝 x, scalarSpherePoint r y ∈ U := hpcont (hU.mem_nhds hpx)
  have hne : ∀ᶠ y in 𝓝 x, y ≠ (0:E) := (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set E)).mem_nhds hx
  have he : angularRotation k l (fun y => f (scalarSpherePoint r y)) =ᶠ[𝓝 x]
      fun y => angularRotation k l f (scalarSpherePoint r y) := by
    filter_upwards [hnear,hne] with y hy hy'
    exact scalarSphereSlice_rotation_local hU hf hy' hy k l
  rw [(scalar_rotation_congr he i j).eq_of_nhds]
  obtain ⟨F,hF,hFf⟩ := scalar_local_extension hU hf hpx
  have hh : DifferentiableAt ℝ (angularRotation k l f) (scalarSpherePoint r x) :=
    ((angularRotation_smooth hF k l).differentiable (by simp) _).congr_of_eventuallyEq
      (scalar_rotation_congr hFf k l).symm
  exact scalarSphereSlice_rotation r hx hh i j

lemma scalarSphereSlice_laplacian {U : Set E} (hU : IsOpen U) {r : ℝ}
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ≠ 0)
    (hpx : scalarSpherePoint r x ∈ U) :
    angularLaplacian (fun y => f (scalarSpherePoint r y)) x =
      angularLaplacian f (scalarSpherePoint r x) := by
  unfold angularLaplacian
  simp only [scalarSphereSlice_rotation_twice hU hf hx hpx]
end MolecularGround
