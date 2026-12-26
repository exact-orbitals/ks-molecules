module
public import MolecularGround.Analysis.ContinuumRealWarpRHS
public import MolecularGround.Analysis.ContinuumDistortionSource
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarp_tailSource_ae (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : θ R=0)
    (m : ℕ) (S : Set ContinuumSphere) :
    continuumRealWarp θ σ (continuumMomentPhysicalTail (fun _=>0) m R S)=ᵐ[volume]
      (fun x=>continuumDistortionSourceFactor m θ (-(σ:ℂ)*Complex.I) x*
        continuumMomentPhysicalTail (fun _=>0) m R S x) := by
  have hMP := continuumPolarPoint_measurePreserving
  have hEq : ∀ p : ContinuumPolar,
      continuumRealWarp θ σ (continuumMomentPhysicalTail (fun _=>0) m R S) (continuumPolarPoint p)=
      continuumDistortionSourceFactor m θ (-(σ:ℂ)*Complex.I) (continuumPolarPoint p)*
        continuumMomentPhysicalTail (fun _=>0) m R S (continuumPolarPoint p) := by
    intro p
    let r := (p.2:ℝ)
    let L := Real.exp (σ*θ r)
    let q := continuumRealDistortion θ σ r
    have hr : 0<r := p.2.property
    have hL : 0<L := Real.exp_pos _
    have hq : q=r*L := rfl
    have hqpos : 0<q := by rw [hq];positivity
    let P : ContinuumPolar := (p.1,⟨q,hqpos⟩)
    have hn := continuumPolarPoint_norm p
    have hWarp : continuumRealWarpMap θ σ (continuumPolarPoint p)=continuumPolarPoint P := by
      unfold continuumRealWarpMap continuumRealWarpScale
      rw [hn,continuumPolarPoint_smul,continuumPolarPoint_smul]
      change L • (r • (p.1:R3))=q • (p.1:R3)
      rw [smul_smul,hq,mul_comm L r]
    unfold continuumRealWarp
    rw [hWarp,continuumMomentPhysicalTail_apply,continuumMomentPhysicalTail_apply,
      continuumDistortionSourceFactor_realDistortion m θ σ r _ hn]
    unfold continuumRealWarpScale
    rw [hn]
    have hφ := continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hB hτ
    have hφR := continuumRealDistortion_eq_id θ σ R hflat
    have hI : (R<q)=(R<r) := by
      apply propext
      change R<continuumRealDistortion θ σ r ↔ R<r
      nth_rw 1 [←hφR]
      exact hφ.lt_iff_lt
    have hReal : ∀ t : ℝ,continuumMomentRay (fun _=>0) t=(t:ℂ) := by
      intro t
      unfold continuumMomentRay
      simp
    unfold continuumMomentReducedTail
    change L • ((S×ˢIoi R).indicator (fun p : ContinuumSphere×ℝ=>((continuumMomentRay (fun _=>0) p.2)^m)⁻¹) (p.1,q)/(q:ℂ)) =
      (Real.exp (-((m:ℝ)*σ*θ r)):ℂ)*((S×ˢIoi R).indicator (fun p : ContinuumSphere×ℝ=>((continuumMomentRay (fun _=>0) p.2)^m)⁻¹) (p.1,r)/(r:ℂ))
    have hMem : ((p.1,q) ∈ S×ˢIoi R) ↔ ((p.1,r) ∈ S×ˢIoi R) := by simp only [mem_prod,mem_Ioi,hI]
    by_cases hp : (p.1,r)∈S×ˢIoi R
    · rw [indicator_of_mem (hMem.mpr hp),indicator_of_mem hp,hReal,hReal,Complex.real_smul]
      have hexp : Real.exp (-((m:ℝ)*σ*θ r))=L⁻¹^m := by
        unfold L
        rw [←Real.exp_neg,←Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp,hq]
      push_cast
      have hr' : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
      have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
      rw [mul_pow,mul_inv]
      field_simp [hr',hL']
      rw [←mul_pow];simp [one_div,hL']
    · rw [indicator_of_notMem (fun h=>hp (hMem.mp h)),indicator_of_notMem hp]
      simp
  have hFinal := (continuumPolarPoint_measurableEmbedding.ae_map_iff
      (μ:=continuumPolarMeasure)
      (p:=fun x=>continuumRealWarp θ σ (continuumMomentPhysicalTail (fun _=>0) m R S) x=
        continuumDistortionSourceFactor m θ (-(σ:ℂ)*Complex.I) x*continuumMomentPhysicalTail (fun _=>0) m R S x)).mpr
      (Eventually.of_forall hEq)
  rwa [hMP.map_eq] at hFinal

end MolecularGround
