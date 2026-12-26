module
public import MolecularGround.Analysis.ContinuumRealWarpInverseProfile
public import MolecularGround.Analysis.ContinuumRealWarpAE
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarpMap_norm (θ : ℝ→ℝ) (σ : ℝ) (x : R3) :
    ‖continuumRealWarpMap θ σ x‖=continuumRealDistortion θ σ ‖x‖ := by
  unfold continuumRealWarpMap continuumRealWarpScale continuumRealDistortion
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_comm]

theorem continuumRealWarp_comp_inverse (θ η : ℝ→ℝ) (σ : ℝ)
    (h : ∀ r,η (continuumRealDistortion θ σ r)+θ r=0)
    (u : R3→ℂ) : continuumRealWarp θ σ (continuumRealWarp η σ u)=u := by
  funext x
  have hn := continuumRealWarpMap_norm θ σ x
  have he : continuumRealWarpScale θ σ x*continuumRealWarpScale η σ (continuumRealWarpMap θ σ x)=1 := by
    unfold continuumRealWarpScale
    rw [hn,←Real.exp_add,←mul_add,add_comm (θ ‖x‖),h,mul_zero,Real.exp_zero]
  have hM : continuumRealWarpMap η σ (continuumRealWarpMap θ σ x)=x := by
    unfold continuumRealWarpMap at *
    rw [smul_smul,mul_comm,he,one_smul]
  unfold continuumRealWarp
  rw [smul_smul,he,hM,one_smul]

theorem continuumRealWarpH1_surjective (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/4)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (v : ContinuumPhysicalH1) :
    ∃ u : ContinuumPhysicalH1,∀ i,
      continuumPhysicalH1Jet i v=ᵐ[volume] fun x=>continuumWarpedH1FieldJet θ σ u x i := by
  obtain ⟨η,hη,hηB,hητ,hηflat,hInvL,hInvR,hAdd⟩ :=
    continuumRealWarpInverseProfile_exists θ hθ σ T M R hR hT hM hsmall hB hτ hflat
  have hηsmall : |σ| * (2*T)≤1/2 := by linarith only [hsmall]
  have hsmall' : |σ| * T≤1/2 := hsmall.trans (by norm_num)
  obtain ⟨u,hu⟩ := continuumRealWarpH1_exists η hη σ (2*T) M R hR (by positivity) hM hηsmall hηB hητ hηflat v
  obtain ⟨w,hw⟩ := continuumRealWarpH1_exists θ hθ σ T M R hR hT hM hsmall' hB hτ hflat u
  have hηθ : ∀ r,η (continuumRealDistortion θ σ r)+θ r=0 := by
    intro r
    have he := hAdd (continuumRealDistortion θ σ r)
    rw [hInvR,add_comm] at he
    exact he
  have hu0 : continuumPhysicalH1Jet none u=ᵐ[volume] continuumRealWarp η σ (continuumPhysicalH1Jet none v) := hu none
  have hm : Measurable (continuumRealWarp η σ (continuumPhysicalH1Jet none v)) := by
    unfold continuumRealWarp
    exact (continuumRealWarpScale_measurable η hη.continuous.measurable σ).smul
      ((Lp.stronglyMeasurable (continuumPhysicalH1Jet none v)).measurable.comp (continuumRealWarpMap_smooth η hη σ R hR hηflat).continuous.measurable)
  have hL : MemLp (continuumRealWarp η σ (continuumPhysicalH1Jet none v)) 2 volume :=
    (memLp_congr_ae hu0).1 (Lp.memLp _)
  have hAe := continuumRealWarp_congr_ae θ hθ σ T M R hR hT hM hsmall' hB hτ hflat
    (continuumPhysicalH1Jet none u) (continuumRealWarp η σ (continuumPhysicalH1Jet none v))
    (Lp.stronglyMeasurable _).measurable hm (Lp.memLp _) hL hu0
  rw [continuumRealWarp_comp_inverse θ η σ hηθ] at hAe
  have hw0 : continuumPhysicalH1Jet none w=ᵐ[volume] continuumPhysicalH1Jet none v :=
    (hw none).trans hAe
  have he : w=v := by
    apply sobolevEmbedding_injective (𝕜:=ℂ)
    exact Lp.ext hw0
  subst w
  exact ⟨u,hw⟩

end MolecularGround
