module
public import MolecularGround.Analysis.ContinuumFredholmPhysicalFormBound
public import MolecularGround.Analysis.ContinuumSmoothMultiplierExists
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuumPhysicalH1PhaseMap_exists (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (R M : ℝ) (hR : 0<R) (hM : 0≤M)
    (hflat : ∀ r<R,φ r=φ 0) (hd : ∀ r,|deriv φ r|≤M) :
    ∃ P : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1,
      ∀ v, continuumPhysicalH1Jet none (P v)=ᵐ[volume] fun x=>
        star (Complex.exp ((φ ‖x‖:ℂ)*Complex.I))*continuumPhysicalH1Jet none v x := by
  let a : R3→ℝ := fun x=>continuumRadialWeightCos (fun _=>0) φ ‖x‖
  let b : R3→ℝ := fun x=>continuumRadialWeightSin (fun _=>0) φ ‖x‖
  have hab : IsBoundedSmooth a ∧ IsBoundedSmooth b := continuumRadialWeight_boundedSmooth (fun _=>0) φ contDiff_const hφ R 0 0 M
    hR le_rfl hM (by simp) hflat (by simp) (by simp) hd
  obtain ⟨ha,hb⟩ := hab
  have hσ (x : R3) : (a x:ℂ)+Complex.I*(b x:ℂ)=star (Complex.exp ((φ ‖x‖:ℂ)*Complex.I)) := by
    have h := continuumRadialWeight_scalar (fun _=>0) φ ‖x‖
    simp only [Real.exp_zero,Complex.ofReal_one,one_pow,mul_one] at h
    have he := congrArg star h
    rw [star_star] at he
    exact he
  obtain ⟨P,hP⟩ := continuumSmoothMultiplier_exists a b ha hb
  refine ⟨P,fun v=>?_⟩
  filter_upwards [hP v] with x hx
  rw [hx,hσ]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuumPhysicalH1PhaseUnit_exists (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (R M : ℝ) (hR : 0<R) (hM : 0≤M)
    (hflat : ∀ r<R,φ r=φ 0) (hd : ∀ r,|deriv φ r|≤M) :
    ∃ P : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1, IsUnit P ∧
      ∀ v, (fun x=>star (continuumPhysicalH1Jet none (P v) x))=ᵐ[volume] fun x=>
        Complex.exp ((φ ‖x‖:ℂ)*Complex.I)*star (continuumPhysicalH1Jet none v x) := by
  obtain ⟨P,hP⟩ := continuumPhysicalH1PhaseMap_exists φ hφ R M hR hM hflat hd
  obtain ⟨Q,hQ⟩ := continuumPhysicalH1PhaseMap_exists (fun r=> -φ r) hφ.neg R M hR hM
    (fun r hr=>by rw [hflat r hr]) (fun r=>by change |deriv (-φ) r|≤M; rw [(hφ.differentiable (by simp) r).hasDerivAt.neg.deriv,abs_neg];exact hd r)
  let a : R3→ℂ := fun x=>star (Complex.exp ((φ ‖x‖:ℂ)*Complex.I))
  have ha (x : R3) : ‖a x‖=1 := by unfold a; rw [norm_star,Complex.norm_exp_ofReal_mul_I]
  have hQ' (v : ContinuumPhysicalH1) : continuumPhysicalH1Jet none (Q v)=ᵐ[volume] fun x=>star (a x)*continuumPhysicalH1Jet none v x := by
    filter_upwards [hQ v] with x hx
    rw [hx]
    unfold a
    rw [star_star]
    congr 1
    rw [Complex.star_def,←Complex.exp_conj]
    congr 1
    simp [map_mul]
  have hinj : Function.Injective (continuumPhysicalH1Jet none) := by
    unfold continuumPhysicalH1Jet ContinuumPhysicalH1
    exact sobolevEmbedding_injective
  have hunit := continuumMultiplier_inverse_generic (continuumPhysicalH1Jet none) hinj P Q a (fun x=>star (a x)) hP hQ' (fun x=>by
    have h := Complex.mul_conj (a x)
    change a x*star (a x)=_ at h
    rw [h,←Complex.sq_norm,ha]
    norm_num)
  refine ⟨P,hunit,fun v=>?_⟩
  filter_upwards [hP v] with x hx
  change star (continuumPhysicalH1Jet none (P v) x)=Complex.exp ((φ ‖x‖:ℂ)*Complex.I)*star (continuumPhysicalH1Jet none v x)
  rw [hx,star_mul,star_star,mul_comm]

end MolecularGround
