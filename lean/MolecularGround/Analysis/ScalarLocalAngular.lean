module
public import MolecularGround.Analysis.ScalarAngular
open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

/-- A function that is smooth on an open set agrees near each point of it with a function that is
smooth everywhere. -/
lemma scalar_local_extension {U : Set E} (hU : IsOpen U) {f : E → H}
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) :
    ∃ F : E → H, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hU x hx
  let b : ContDiffBump x := ⟨ε/4,ε/2,by positivity,by linarith⟩
  have hbs : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hb
  refine ⟨fun y => b y • f y,contDiff_iff_contDiffAt.2 fun y => ?_,?_⟩
  · by_cases hy : y ∈ U
    · exact b.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
    · have hys : y ∉ tsupport (b : E → ℝ) := fun h => hy (hbs h)
      have he : (fun z => b z • f z) =ᶠ[𝓝 y] (fun _ => (0:H)) := by
        filter_upwards [isClosed_tsupport (b : E → ℝ) |>.isOpen_compl.mem_nhds hys] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [Metric.closedBall_mem_nhds x (show 0 < ε/4 by positivity)] with y hy
    rw [b.one_of_mem_closedBall hy,one_smul]

lemma scalar_partial_congr {f g : E → H} {x : E} (h : f =ᶠ[𝓝 x] g) (i : ι) :
    partialDeriv i f =ᶠ[𝓝 x] partialDeriv i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [partialDeriv,hy]

lemma scalar_rotation_congr {f g : E → H} {x : E} (h : f =ᶠ[𝓝 x] g) (i j : ι) :
    angularRotation i j f =ᶠ[𝓝 x] angularRotation i j g := by
  filter_upwards [scalar_partial_congr h i,scalar_partial_congr h j] with y hi hj
  simp only [angularRotation,hi,hj]

lemma scalar_angularLaplacian_congr {f g : E → H} {x : E} (h : f =ᶠ[𝓝 x] g) :
    angularLaplacian f x = angularLaplacian g x := by
  unfold angularLaplacian
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (scalar_rotation_congr (scalar_rotation_congr h i j) i j).eq_of_nhds

lemma scalar_laplacian_congr {f g : E → H} {x : E} (h : f =ᶠ[𝓝 x] g) :
    Δ f x = Δ g x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun ι ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun ι ℝ)]
  dsimp only
  rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The Laplacian in polar coordinates, for a function that is smooth on an open set. -/
lemma scalar_polar_laplacian_local {U : Set E} (hU : IsOpen U) {f : E → H}
    (hf : ContDiffOn ℝ ∞ f U) (dir : E) (hdir : ‖dir‖=1) {r : ℝ} (hr : 0 < r)
    (hx : r • dir ∈ U) :
    Δ f (r • dir) =
      deriv (deriv (fun t : ℝ => f (t • dir))) r +
      (((Fintype.card ι : ℝ)-1)/r) • deriv (fun t : ℝ => f (t • dir)) r +
      (1/r^2:ℝ) • angularLaplacian f (r • dir) := by
  obtain ⟨F,hF,hEq⟩ := scalar_local_extension hU hf hx
  have hEq' : (fun t : ℝ => F (t • dir)) =ᶠ[𝓝 r] (fun t : ℝ => f (t • dir)) :=
    hEq.comp_tendsto (continuous_id.smul continuous_const).continuousAt
  rw [← scalar_laplacian_congr hEq,← scalar_angularLaplacian_congr hEq,
    ← hEq'.deriv.eq_of_nhds,← hEq'.deriv.deriv.eq_of_nhds]
  exact scalar_polar_laplacian hF dir hdir hr

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

end MolecularGround
