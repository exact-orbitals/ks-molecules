module
public import MolecularGround.Analysis.ContinuumWeightedTailContour
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrixIntegral_bound (f g : ContinuumL2) :
    ‖∫ x,f x*g x‖ ≤ ‖f‖*‖g‖ := by
  have hf : MemLp (fun x=>star (f x)) 2 volume := by
    apply (Lp.memLp f).norm.mono' ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
    exact Eventually.of_forall fun x=>by simp
  let fc := hf.toLp _
  have hN : ‖fc‖=‖f‖ := by
    rw [Lp.norm_toLp]
    change _ = (eLpNorm (f : R3 → ℂ) 2 volume).toReal
    congr 1
    apply eLpNorm_congr_norm_ae hf.aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by simp
  have hI : inner ℂ fc g = ∫ x,f x*g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [RCLike.inner_apply]
    change g x*star (fc x)=f x*g x
    rw [hx,star_star,mul_comm]
  rw [←hI,←hN]
  exact norm_inner_le_norm _ _

def continuumMatrixLinear (f : ContinuumL2) : ContinuumL2 →ₗ[ℂ] ℂ where
  toFun g := ∫ x,f x*g x
  map_add' g h := by
    have hfg : Integrable (fun x=>f x*g x) volume := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp g))
    have hfh : Integrable (fun x=>f x*h x) volume := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp h))
    rw [←integral_add hfg hfh]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g h] with x hx
    change f x*(g+h) x=f x*g x+f x*h x
    rw [hx,Pi.add_apply,mul_add]
  map_smul' c g := by
    change (∫ x,f x*(c • g) x)=c • (∫ x,f x*g x)
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c g] with x hx
    rw [hx,Pi.smul_apply]
    simp [smul_eq_mul,mul_left_comm]

set_option backward.isDefEq.respectTransparency false in
def continuumMatrixBilinearLinear : ContinuumL2 →ₗ[ℂ] ContinuumL2 →ₗ[ℂ] ℂ where
  toFun := continuumMatrixLinear
  map_add' f g := by
    ext h
    change (∫ x,(f+g) x*h x)=(∫ x,f x*h x)+(∫ x,g x*h x)
    have hfh : Integrable (fun x=>f x*h x) volume := memLp_one_iff_integrable.mp ((Lp.memLp f).mul (Lp.memLp h))
    have hgh : Integrable (fun x=>g x*h x) volume := memLp_one_iff_integrable.mp ((Lp.memLp g).mul (Lp.memLp h))
    rw [←integral_add hfh hgh]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx,Pi.add_apply,add_mul]
  map_smul' c f := by
    ext h
    change (∫ x,(c • f) x*h x)=c • (∫ x,f x*h x)
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx,Pi.smul_apply]
    simp [smul_eq_mul,mul_assoc]

def continuumMatrixBilinear : ContinuumL2 →L[ℂ] ContinuumL2 →L[ℂ] ℂ :=
  continuumMatrixBilinearLinear.mkContinuous₂ 1 (by intro f g; simpa [continuumMatrixBilinearLinear,continuumMatrixLinear] using continuumMatrixIntegral_bound f g)

theorem continuumMatrixBilinear_apply (f g : ContinuumL2) :
    continuumMatrixBilinear f g = ∫ x,f x*g x := rfl

theorem continuumMatrixBilinear_analytic {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ContinuumL2} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z=>continuumMatrixBilinear (f z) (g z)) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hh := (continuumMatrixBilinear.differentiableAt.comp z (hf z hz).differentiableAt).clm_apply (hg z hz).differentiableAt
  exact hh.differentiableWithinAt

end MolecularGround
