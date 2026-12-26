module
public import MolecularGround.Analysis.ScalarRotationCommutator
public import MolecularGround.Analysis.ScalarLocalAngular
open Set Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

theorem continuumEuler_smooth {f : E → H} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialEuler f) :=
  ContDiff.sum fun i _ => (angular_coord_smooth i).smul (contDiff_partialDeriv hf i)

theorem continuumEulerRotation_comm {f : E → H} (hf : ContDiff ℝ ∞ f)
    (i j : ι) (x : E) :
    angularRotation i j (radialEuler f) x = radialEuler (angularRotation i j f) x := by
  unfold radialEuler
  have hs (k : ι) : ContDiff ℝ ∞ (fun y : E => y k • partialDeriv k f y) :=
    (angular_coord_smooth k).smul (contDiff_partialDeriv hf k)
  rw [angularRotation_sum (s:=Finset.univ) (f:=fun k y=>y k • partialDeriv k f y) (fun k _=>hs k)]
  have he (k : ι) : angularRotation i j (fun y : E => y k) x =
      x i * (if k=j then 1 else 0) - x j * (if k=i then 1 else 0) := by
    unfold angularRotation
    rw [angular_coord_partial,angular_coord_partial]
    simp [smul_eq_mul]
  simp_rw [angularRotation_smul (contDiff_partialDeriv hf _) (angular_coord_smooth _),he,angularRotation_partial_comm hf i j]
  simp only [smul_sub,smul_add,sub_smul,mul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum]
  have h1 : (∑ k, (if k=j then (1:ℝ) else 0) • partialDeriv k f x)=partialDeriv j f x := angular_sum_delta _ _
  have h2 : (∑ k, (if k=i then (1:ℝ) else 0) • partialDeriv k f x)=partialDeriv i f x := angular_sum_delta _ _
  rw [h1,h2]
  have h3 : (∑ k, x k • (if i=k then (1:ℝ) else 0) • partialDeriv j f x)=x i • partialDeriv j f x := by
    simp only [eq_comm (a:=i)]
    rw [←angular_sum_delta (fun k=>x k • partialDeriv j f x) i]
    apply Finset.sum_congr rfl
    intro k hk
    rw [smul_comm]
  have h4 : (∑ k, x k • (if j=k then (1:ℝ) else 0) • partialDeriv i f x)=x j • partialDeriv i f x := by
    simp only [eq_comm (a:=j)]
    rw [←angular_sum_delta (fun k=>x k • partialDeriv i f x) j]
    apply Finset.sum_congr rfl
    intro k hk
    rw [smul_comm]
  rw [h3,h4]
  abel

theorem continuumEuler_congr {f g : E → H} {x : E} (h : f =ᶠ[𝓝 x] g) :
    radialEuler f =ᶠ[𝓝 x] radialEuler g := by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with y hy
  simp only [radialEuler,partialDeriv,hy]

theorem continuumEuler_smooth_local {U : Set E} (hU : IsOpen U)
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (radialEuler f) U := by
  intro x hx
  obtain ⟨F,hF,hEq⟩ := scalar_local_extension hU hf hx
  exact ((continuumEuler_smooth hF).contDiffAt.congr_of_eventuallyEq (continuumEuler_congr hEq).symm).contDiffWithinAt

theorem continuumRotation_smooth_local {U : Set E} (hU : IsOpen U)
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) (i j : ι) : ContDiffOn ℝ ∞ (angularRotation i j f) U := by
  intro x hx
  obtain ⟨F,hF,hEq⟩ := scalar_local_extension hU hf hx
  exact ((angularRotation_smooth hF i j).contDiffAt.congr_of_eventuallyEq (scalar_rotation_congr hEq i j).symm).contDiffWithinAt

theorem continuumLaplacian_smooth_local {U : Set E} (hU : IsOpen U)
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (angularLaplacian f) U := by
  unfold angularLaplacian
  exact contDiffOn_const.smul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    continuumRotation_smooth_local hU (continuumRotation_smooth_local hU hf i j) i j)

theorem continuumEuler_radial_deriv_local {U : Set E} (hU : IsOpen U)
    {f : E → H} (hf : ContDiffOn ℝ ∞ f U) (r : ℝ) (dir : E) (hx : r • dir∈U) :
    radialEuler f (r • dir)=r • deriv (fun t : ℝ => f (t • dir)) r := by
  obtain ⟨F,hF,hEq⟩ := scalar_local_extension hU hf hx
  have hEq' : (fun t : ℝ => F (t • dir)) =ᶠ[𝓝 r] (fun t : ℝ => f (t • dir)) :=
    hEq.comp_tendsto (continuous_id.smul continuous_const).continuousAt
  rw [←(continuumEuler_congr hEq).eq_of_nhds,←hEq'.deriv.eq_of_nhds,angular_ray_deriv hF dir]
  simp only [radialEuler,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

end MolecularGround
