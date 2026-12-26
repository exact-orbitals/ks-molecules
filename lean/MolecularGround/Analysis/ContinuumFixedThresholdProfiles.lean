module
public import MolecularGround.Analysis.ContinuumFixedThresholdRamp
open Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumFixedThresholdAngle (R η : ℝ) : ℝ→ℝ :=
  continuumFixedRamp R (2*R) (4*η)

def continuumFixedThresholdPhase (R L η : ℝ) : ℝ→ℝ :=
  continuumFixedRamp (2*R) L (-Real.pi/2+2*η)

theorem continuumFixedThresholdProfiles (R L η δ M : ℝ)
    (hR : 0<R) (hL : 2*R<L) (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) (hRamp : 8*η*M≤1) :
    let θ := continuumFixedThresholdAngle R η
    let τ := fun r=>r*deriv θ r
    let β := continuumFixedThresholdPhase R L η
    ∃ P≥0,
    ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ β ∧ Measurable τ ∧
    (∀ r,|θ r|≤1) ∧ (∀ r,|τ r|≤1) ∧
    (∀ r≤R,θ r=0) ∧ (∀ r≥2*R,θ r=4*η) ∧
    (∀ r<R,θ r-β r=θ 0-β 0) ∧
    (∀ r,|deriv θ r-deriv β r|≤P) ∧
    (∀ r<L,|deriv θ r|+|deriv β r|≤P) ∧
    (∀ r<L,(β r=0 ∧ |τ r|≤1) ∨ (τ r=0 ∧ -Real.pi/2+2*η≤β r ∧ β r≤0)) ∧
    (∀ r<R,θ r=0 ∧ τ r=0 ∧ β r=0 ∧ deriv θ r=0 ∧ deriv β r=0) ∧
    (∀ r≥L,θ r=4*η ∧ τ r=0 ∧ β r= -Real.pi/2+2*η ∧ deriv β r=0 ∧ deriv θ r=0) := by
  intro θ τ β
  have hθ : ContDiff ℝ ∞ θ := continuumFixedRamp_smooth _ _ _
  have hβ : ContDiff ℝ ∞ β := continuumFixedRamp_smooth _ _ _
  have hβend : -Real.pi/2+2*η≤0 := by linarith [Real.pi_pos]
  have hFlat (r : ℝ) (hr : r≤R) : θ r=0 := continuumFixedRamp_left (by linarith) hr
  have hTail (r : ℝ) (hr : 2*R≤r) : θ r=4*η := continuumFixedRamp_right (by linarith) hr
  have hθD (r : ℝ) : |deriv θ r|≤4*η*M/R := by
    change |deriv (continuumFixedRamp R (2*R) (4*η)) r|≤_
    have h := continuumFixedRamp_deriv_bound (c:=4*η) (a:=R) (b:=2*R) (by linarith) hMd r
    rwa [abs_of_nonneg (by positivity : 0≤4*η),show 2*R-R=R by ring] at h
  have hβD (r : ℝ) : |deriv β r|≤|-Real.pi/2+2*η| *M/(L-2*R) :=
    continuumFixedRamp_deriv_bound hL hMd r
  have hθ0 (r : ℝ) (hr : r≤R) : deriv θ r=0 := continuumFixedRamp_deriv_left (by linarith) hr
  have hθ1 (r : ℝ) (hr : 2*R≤r) : deriv θ r=0 := continuumFixedRamp_deriv_right (by linarith) hr
  have hβ0 (r : ℝ) (hr : r≤2*R) : β r=0 := continuumFixedRamp_left hL hr
  have hβD0 (r : ℝ) (hr : r≤2*R) : deriv β r=0 := continuumFixedRamp_deriv_left hL hr
  have hτB (r : ℝ) : |τ r|≤1 := by
    by_cases hr : r≤R
    · unfold τ
      rw [hθ0 r hr,mul_zero,abs_zero]
      norm_num
    by_cases hr' : 2*R≤r
    · unfold τ
      rw [hθ1 r hr',mul_zero,abs_zero]
      norm_num
    · have hp : 0<r := hR.trans (lt_of_not_ge hr)
      unfold τ
      rw [abs_mul,abs_of_nonneg hp.le]
      have h := mul_le_mul (le_of_not_ge hr') (hθD r) (abs_nonneg _) (by positivity : 0≤2*R)
      have he : 2*R*(4*η*M/R)=8*η*M := by field_simp;ring
      exact h.trans (he ▸ hRamp)
  let P := 4*η*M/R+|-Real.pi/2+2*η| *M/(L-2*R)
  have hP : 0≤P := by unfold P;positivity
  have hD (r : ℝ) : |deriv θ r|+|deriv β r|≤P := add_le_add (hθD r) (hβD r)
  refine ⟨P,hP,hθ,hβ,measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable),?_,hτB,hFlat,hTail,?_,
    fun r=>(abs_sub _ _).trans (hD r),fun r _=>hD r,?_,?_,?_⟩
  · intro r
    obtain ⟨h1,h2⟩ := continuumFixedRamp_range_pos (a:=R) (b:=2*R) (c:=4*η) (by positivity) r
    change |continuumFixedRamp R (2*R) (4*η) r|≤1
    rw [abs_of_nonneg h1]
    linarith [Real.pi_lt_four]
  · intro r hr
    rw [hFlat r hr.le,hβ0 r (by linarith),hFlat 0 hR.le,hβ0 0 (by linarith)]
  · intro r hr
    by_cases h : r≤2*R
    · exact Or.inl ⟨hβ0 r h,hτB r⟩
    · exact Or.inr ⟨by unfold τ;rw [hθ1 r (le_of_not_ge h),mul_zero],
        continuumFixedRamp_range_neg hβend r |>.1,continuumFixedRamp_range_neg hβend r |>.2⟩
  · intro r hr
    exact ⟨hFlat r hr.le,by unfold τ;rw [hθ0 r hr.le,mul_zero],hβ0 r (by linarith),
      hθ0 r hr.le,hβD0 r (by linarith)⟩
  · intro r hr
    have hr' : 2*R≤r := hL.le.trans hr
    exact ⟨hTail r hr',by unfold τ;rw [hθ1 r hr',mul_zero],
      continuumFixedRamp_right hL hr,continuumFixedRamp_deriv_right hL hr,hθ1 r hr'⟩

end MolecularGround
