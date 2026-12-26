module
public import MolecularGround.Analysis.ContinuumContourSlopeBound
public import MolecularGround.Analysis.ContinuumFixedThresholdRamp
open MeasureTheory Set Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumLensBump (s a b t : ℝ) (r : ℝ) : ℝ :=
  continuumFixedRamp s a 1 r*(1-continuumFixedRamp b t 1 r)

theorem continuumLensBump_smooth (s a b t : ℝ) : ContDiff ℝ ∞ (continuumLensBump s a b t) :=
  (continuumFixedRamp_smooth s a 1).mul (contDiff_const.sub (continuumFixedRamp_smooth b t 1))

theorem continuumLensBump_range (s a b t r : ℝ) :
    0 ≤ continuumLensBump s a b t r ∧ continuumLensBump s a b t r ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := continuumFixedRamp_range_pos (a:=s) (b:=a) (c:=1) (by norm_num) r
  obtain ⟨h₃,h₄⟩ := continuumFixedRamp_range_pos (a:=b) (b:=t) (c:=1) (by norm_num) r
  unfold continuumLensBump
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄),mul_le_one₀ h₂ (sub_nonneg.mpr h₄) (by linarith)⟩

theorem continuumLensBump_left {s a b t r : ℝ} (hsa : s < a) (hr : r ≤ s) :
    continuumLensBump s a b t r=0 := by
  unfold continuumLensBump
  rw [continuumFixedRamp_left hsa hr,zero_mul]

theorem continuumLensBump_right {s a b t r : ℝ} (hbt : b < t) (hr : t ≤ r) :
    continuumLensBump s a b t r=0 := by
  unfold continuumLensBump
  rw [continuumFixedRamp_right hbt hr,sub_self,mul_zero]

theorem continuumLensBump_middle {s a b t r : ℝ} (hsa : s < a) (hbt : b < t) (har : a ≤ r) (hrb : r ≤ b) :
    continuumLensBump s a b t r=1 := by
  unfold continuumLensBump
  rw [continuumFixedRamp_right hsa har,continuumFixedRamp_left hbt hrb]
  norm_num

theorem continuumLensBump_deriv_bound (s a b t M : ℝ) (hsa : s < a) (hbt : b < t)
    (hM : 0 ≤ M) (hMd : ∀ x,|deriv Real.smoothTransition x| ≤ M) (r : ℝ) :
    |deriv (continuumLensBump s a b t) r| ≤ M/(a-s)+M/(t-b) := by
  have hD₁ := (continuumFixedRamp_smooth s a 1).differentiable (by simp) r
  have hD₂ := (continuumFixedRamp_smooth b t 1).differentiable (by simp) r
  have hD := hD₁.hasDerivAt.mul ((hasDerivAt_const r (1:ℝ)).sub hD₂.hasDerivAt)
  have h := hD.deriv
  change deriv (continuumLensBump s a b t) r=_ at h
  rw [h,zero_sub]
  obtain ⟨h₁,h₂⟩ := continuumFixedRamp_range_pos (a:=s) (b:=a) (c:=1) (by norm_num) r
  obtain ⟨h₃,h₄⟩ := continuumFixedRamp_range_pos (a:=b) (b:=t) (c:=1) (by norm_num) r
  calc
    _ ≤ |deriv (continuumFixedRamp s a 1) r*(1-continuumFixedRamp b t 1 r)|+
        |continuumFixedRamp s a 1 r*(-deriv (continuumFixedRamp b t 1) r)| := abs_add_le _ _
    _ ≤ M/(a-s)+M/(t-b) := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h₄)]
      have d₁ := continuumFixedRamp_deriv_bound (c:=1) hsa hMd r
      have d₂ := continuumFixedRamp_deriv_bound (c:=1) hbt hMd r
      simp only [abs_one,one_mul] at d₁ d₂
      apply add_le_add
      · exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans d₁
      · exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans d₂

theorem continuumLensBump_weighted_deriv_bound (s a b t M : ℝ)
    (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (hM : 0 ≤ M) (hMd : ∀ x,|deriv Real.smoothTransition x| ≤ M) (r : ℝ) :
    |r*deriv (continuumLensBump s a b t) r| ≤ t*(M/(a-s)+M/(t-b)) := by
  have ht : 0 < t := hs.trans (hsa.trans_le (hab.trans hbt.le))
  have hB : 0 ≤ t*(M/(a-s)+M/(t-b)) := by positivity
  by_cases hl : r ≤ s
  · rw [continuumDeriv_flat_left _ (continuumLensBump_smooth s a b t) s 0 r
      (fun _ hr=>continuumLensBump_left hsa hr) hl,mul_zero,abs_zero]
    exact hB
  by_cases hr : t ≤ r
  · rw [continuumDeriv_flat_right _ (continuumLensBump_smooth s a b t) t 0 r
      (fun _ hr=>continuumLensBump_right hbt hr) hr,mul_zero,abs_zero]
    exact hB
  have hrp := hs.trans (lt_of_not_ge hl)
  rw [abs_mul,abs_of_nonneg hrp.le]
  exact mul_le_mul (lt_of_not_ge hr).le (continuumLensBump_deriv_bound s a b t M hsa hbt hM hMd r) (abs_nonneg _) ht.le

def continuumLensProfile (θ : ℝ → ℝ) (β s a b t : ℝ) (r : ℝ) : ℝ :=
  θ r+β*continuumLensBump s a b t r

theorem continuumLensProfile_smooth (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (β s a b t : ℝ) :
    ContDiff ℝ ∞ (continuumLensProfile θ β s a b t) :=
  hθ.add (contDiff_const.mul (continuumLensBump_smooth s a b t))

theorem continuumLensProfile_outside (θ : ℝ → ℝ) (β s a b t : ℝ) (hsa : s < a) (hbt : b < t)
    (r : ℝ) (hr : r∉Ioc s t) : continuumLensProfile θ β s a b t r=θ r := by
  by_cases hl : r ≤ s
  · simp [continuumLensProfile,continuumLensBump_left hsa hl]
  · have ht : t ≤ r := by
      by_contra! h
      exact hr ⟨lt_of_not_ge hl,h.le⟩
    simp [continuumLensProfile,continuumLensBump_right hbt ht]

theorem continuumLensProfile_range (θ : ℝ → ℝ) (α β s a b t r : ℝ) (hθ : θ r=α) :
    min 0 β ≤ continuumLensProfile θ β s a b t r-α ∧ continuumLensProfile θ β s a b t r-α ≤ max 0 β := by
  obtain ⟨h₁,h₂⟩ := continuumLensBump_range s a b t r
  unfold continuumLensProfile
  rw [hθ,add_sub_cancel_left]
  by_cases hβ : 0 ≤ β
  · rw [min_eq_left hβ,max_eq_right hβ]
    exact ⟨mul_nonneg hβ h₁,mul_le_of_le_one_right hβ h₂⟩
  · have hn : β ≤ 0 := le_of_not_ge hβ
    rw [min_eq_right hn,max_eq_left hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonpos_left h₂ hn],mul_nonpos_of_nonpos_of_nonneg hn h₁⟩

theorem continuumLensProfile_middle (θ : ℝ → ℝ) (β s a b t : ℝ) (hsa : s < a) (hbt : b < t)
    (r : ℝ) (har : a ≤ r) (hrb : r ≤ b) : continuumLensProfile θ β s a b t r=θ r+β := by
  simp [continuumLensProfile,continuumLensBump_middle hsa hbt har hrb]

theorem continuumLensProfile_bounds (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (β s a b t B T M : ℝ) (hs : 0 < s) (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (hθB : ∀ r,|θ r| ≤ B) (hτ : ∀ r,|r*deriv θ r| ≤ T)
    (hM : 0 ≤ M) (hMd : ∀ x,|deriv Real.smoothTransition x| ≤ M) :
    let θ' := continuumLensProfile θ β s a b t
    (∀ r, |θ' r| ≤ B+|β|) ∧
    ∀ r,|r*deriv θ' r| ≤ T+|β| *(t*(M/(a-s)+M/(t-b))) := by
  intro θ'
  refine ⟨?_,?_⟩
  · intro r
    obtain ⟨h₁,h₂⟩ := continuumLensBump_range s a b t r
    calc
      |θ' r| ≤ |θ r|+|β*continuumLensBump s a b t r| := abs_add_le _ _
      _ ≤ B+|β| := by rw [abs_mul,abs_of_nonneg h₁]; exact add_le_add (hθB r) (mul_le_of_le_one_right (abs_nonneg _) h₂)
  · intro r
    have hD := ((hθ.differentiable (by simp) r).hasDerivAt.add
      (((continuumLensBump_smooth s a b t).differentiable (by simp) r).hasDerivAt.const_mul β)).deriv
    change deriv θ' r=_ at hD
    rw [hD,mul_add,show r*(β*deriv (continuumLensBump s a b t) r)=β*(r*deriv (continuumLensBump s a b t) r) by ring]
    have h := mul_le_mul_of_nonneg_left (continuumLensBump_weighted_deriv_bound s a b t M hs hsa hab hbt hM hMd r) (abs_nonneg β)
    exact (abs_add_le _ _).trans (add_le_add (hτ r) (by rw [abs_mul]; exact h))

end MolecularGround
