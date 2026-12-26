module
public import MolecularGround.Analysis.ContinuumStretchedWeight
open Filter Set Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealDistortion (θ : ℝ → ℝ) (σ r : ℝ) : ℝ :=
  r*Real.exp (σ*θ r)

def continuumRealDistortionSlope (θ : ℝ → ℝ) (σ r : ℝ) : ℝ :=
  Real.exp (σ*θ r)*(1+σ*r*deriv θ r)

theorem continuumRealDistortion_hasDerivAt (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (σ r : ℝ) :
    HasDerivAt (continuumRealDistortion θ σ) (continuumRealDistortionSlope θ σ r) r := by
  unfold continuumRealDistortion continuumRealDistortionSlope
  have h := (hasDerivAt_id r).mul (((hθ.differentiable (by simp) r).hasDerivAt.const_mul σ).exp)
  convert h using 1
  · congr 1
  · simp only [id_eq,one_mul]
    ring

theorem continuumRealDistortion_smooth (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ) :
    ContDiff ℝ ∞ (continuumRealDistortion θ σ) := by
  unfold continuumRealDistortion
  fun_prop

theorem continuumRealDistortion_slope_bounds (θ : ℝ → ℝ) (σ r T M : ℝ) (hT : 0≤T) (hM : 0≤M)
    (hsmall : |σ| *T≤1/2) (hθ : |θ r|≤M) (hτ : |r*deriv θ r|≤T) :
    Real.exp (-(|σ| *M))/2 ≤ continuumRealDistortionSlope θ σ r ∧
      continuumRealDistortionSlope θ σ r ≤ (3/2)*Real.exp (|σ| *M) := by
  have ht : |σ*r*deriv θ r|≤1/2 := by
    rw [mul_assoc,abs_mul]
    exact (mul_le_mul_of_nonneg_left hτ (abs_nonneg σ)).trans hsmall
  have hs : |σ*θ r|≤|σ| *M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hθ (abs_nonneg σ)
  have hLo : (1/2:ℝ)≤1+σ*r*deriv θ r := by linarith [(abs_le.mp ht).1]
  have hHi : 1+σ*r*deriv θ r≤3/2 := by linarith [(abs_le.mp ht).2]
  have hExpLo := Real.exp_le_exp.mpr (abs_le.mp hs).1
  have hExpHi := Real.exp_le_exp.mpr (abs_le.mp hs).2
  unfold continuumRealDistortionSlope
  constructor
  · rw [div_eq_mul_inv]
    exact mul_le_mul hExpLo (by norm_num at hLo ⊢;exact hLo) (by norm_num) (Real.exp_nonneg _)
  · rw [mul_comm (3/2:ℝ)]
    exact mul_le_mul hExpHi hHi (by linarith) (Real.exp_nonneg _)

theorem continuumRealDistortion_strictMono (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| *T≤1/2)
    (hθB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) :
    StrictMono (continuumRealDistortion θ σ) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(continuumRealDistortion_hasDerivAt θ hθ σ r).deriv]
  exact (show 0<Real.exp (-(|σ| *M))/2 by positivity).trans_le
    (continuumRealDistortion_slope_bounds θ σ r T M hT hM hsmall (hθB r) (hτ r)).1

theorem continuumRealDistortion_surjective (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ M : ℝ) (hM : 0≤M) (hθB : ∀ r,|θ r|≤M) :
    Function.Surjective (continuumRealDistortion θ σ) := by
  let φ := continuumRealDistortion θ σ
  have hφ : Continuous φ := (continuumRealDistortion_smooth θ hθ σ).continuous
  let c := Real.exp (-(|σ| *M))
  have hc : 0<c := Real.exp_pos _
  have hExp (r : ℝ) : c≤Real.exp (σ*θ r) := by
    apply Real.exp_le_exp.mpr
    have hs : |σ*θ r|≤|σ| *M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hθB r) (abs_nonneg σ)
    exact (abs_le.mp hs).1
  intro y
  let L := -( |y|+1)/c
  let R := (|y|+1)/c
  have hL : L≤0 := by unfold L; exact div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg y]) hc.le
  have hR : 0≤R := by unfold R;positivity
  have hLR : L≤R := hL.trans hR
  have hyl : φ L≤y := by
    have h := mul_le_mul_of_nonpos_left (hExp L) hL
    change φ L≤L*c at h
    have he : L*c=-(|y|+1) := by unfold L;field_simp [hc.ne']
    rw [he] at h
    linarith [neg_abs_le y]
  have hyr : y≤φ R := by
    have h := mul_le_mul_of_nonneg_left (hExp R) hR
    change R*c≤φ R at h
    have he : R*c=|y|+1 := by unfold R;field_simp [hc.ne']
    rw [he] at h
    linarith [le_abs_self y]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hLR hφ.continuousOn ⟨hyl,hyr⟩
  exact ⟨r,he⟩

theorem continuumRealDistortion_eq_id (θ : ℝ → ℝ) (σ r : ℝ) (h : θ r=0) :
    continuumRealDistortion θ σ r=r := by simp [continuumRealDistortion,h]

end MolecularGround
