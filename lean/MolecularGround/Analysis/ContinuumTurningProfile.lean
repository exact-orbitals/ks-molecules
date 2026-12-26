module
public import MolecularGround.Analysis.ContinuumLogProfile
public import MolecularGround.Analysis.ContinuumFixedThresholdProfiles
open Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLogTransition_range (S W r : ℝ) :
    0≤continuumLogTransition S W r ∧ continuumLogTransition S W r≤1 := by
  unfold continuumLogTransition
  split
  · norm_num
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem continuumLogTransition_mono {S W : ℝ} (hS : 0<S) (hW : 0<W) :
    Monotone (continuumLogTransition S W) := by
  intro x y hxy
  by_cases hx : x≤S
  · rw [continuumLogTransition_flat hx]
    exact (continuumLogTransition_range _ _ _).1
  · have hx' : 0<x := hS.trans (lt_of_not_ge hx)
    have hy' : 0<y := hx'.trans_le hxy
    rw [continuumLogTransition_eq_of_pos hS hW hx',continuumLogTransition_eq_of_pos hS hW hy']
    apply Real.smoothTransition.monotone
    apply div_le_div_of_nonneg_right _ hW.le
    exact Real.strictMonoOn_log.monotoneOn (by positivity : 0<x/S) (by positivity : 0<y/S)
      (div_le_div_of_nonneg_right hxy hS.le)

def continuumTurningAngle (R η S W a : ℝ) : ℝ→ℝ :=
  fun r=>continuumFixedThresholdAngle R η r+(a-4*η)*continuumLogTransition S W r

theorem continuumTurningAngle_flat (R η S W a r : ℝ) (hr : r≤S) :
    continuumTurningAngle R η S W a r=continuumFixedThresholdAngle R η r := by
  unfold continuumTurningAngle
  rw [continuumLogTransition_flat hr,mul_zero,add_zero]

/-- An arbitrary later contour with the exact shared inner profile and a smooth
logarithmic turn, and all derivative data for the weighted exterior estimate. -/
theorem continuumTurningProfiles (R L S W η δ a σ M : ℝ)
    (hR : 0<R) (hL : 2*R<L) (hS : L≤S) (hW : 0<W)
    (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (ha : 4*η≤a) (ha' : a≤Real.pi/2+δ)
    (hM : 0≤M) (hMd : ∀ t,|deriv Real.smoothTransition t|≤M)
    (hOuter : (a-4*η)*M/W≤η) (hσ : η/Real.sqrt S≤σ)
    (hBase : ∀ r,|r*deriv (continuumFixedThresholdAngle R η) r|≤1) :
    let θ := continuumTurningAngle R η S W a
    let τ := fun r=>r*deriv θ r
    let β := continuumFixedThresholdPhase R L η
    let P := 1/R+|-Real.pi/2+2*η| * M/(L-2*R)
    0≤P ∧ ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ β ∧ Measurable τ ∧
      (∀ r,0≤θ r ∧ θ r≤a) ∧ (∀ r,|τ r|≤1) ∧
      (∀ r≤R,θ r=0) ∧ (∀ r≤S,θ r=continuumFixedThresholdAngle R η r) ∧
      (∀ r≥S*Real.exp W,θ r=a) ∧
      (∀ r<R,θ r-β r=θ 0-β 0) ∧
      (∀ r,|deriv θ r-deriv β r|≤P) ∧ (∀ r<L,|deriv θ r|+|deriv β r|≤P) ∧
      (∀ r<L,(β r=0 ∧ |τ r|≤1) ∨ (τ r=0 ∧ -Real.pi/2+2*η≤β r ∧ β r≤0)) ∧
      (∀ r<R,θ r=0 ∧ τ r=0 ∧ β r=0 ∧ deriv θ r=0 ∧ deriv β r=0) ∧
      (∀ r≥L,4*η≤θ r ∧ θ r≤Real.pi/2+δ ∧ 0≤τ r ∧ τ r≤η ∧
        β r= -Real.pi/2+2*η ∧ deriv β r=0 ∧ |deriv θ r| * Real.sqrt r≤σ) := by
  intro θ τ β P
  have hS0 : 0<S := (by linarith : 0<L).trans_le hS
  let θb := continuumFixedThresholdAngle R η
  let ℓ := continuumLogTransition S W
  have hθb : ContDiff ℝ ∞ θb := continuumFixedRamp_smooth _ _ _
  have hℓ : ContDiff ℝ ∞ ℓ := continuumLogTransition_contDiff hS0 hW
  have hθ : ContDiff ℝ ∞ θ := hθb.add (contDiff_const.mul hℓ)
  have hβ : ContDiff ℝ ∞ β := continuumFixedRamp_smooth _ _ _
  have hθD (r : ℝ) : deriv θ r=deriv θb r+(a-4*η)*deriv ℓ r :=
    ((hθb.differentiable (by simp) r).hasDerivAt.add ((hℓ.differentiable (by simp) r).hasDerivAt.const_mul (a-4*η))).deriv
  have hℓ0 (r : ℝ) (hr : r≤S) : deriv ℓ r=0 := continuumDeriv_flat_left ℓ hℓ S 0 r (fun _ h=>continuumLogTransition_flat h) hr
  have hbFlat (r : ℝ) (hr : r≤R) : θb r=0 := continuumFixedRamp_left (by linarith) hr
  have hbTail (r : ℝ) (hr : 2*R≤r) : θb r=4*η := continuumFixedRamp_right (by linarith) hr
  have hbD0 (r : ℝ) (hr : r≤R) : deriv θb r=0 := continuumFixedRamp_deriv_left (by linarith) hr
  have hbD1 (r : ℝ) (hr : 2*R≤r) : deriv θb r=0 := continuumFixedRamp_deriv_right (by linarith) hr
  have hFlat (r : ℝ) (hr : r≤S) : θ r=θb r := continuumTurningAngle_flat R η S W a r hr
  have hDflat (r : ℝ) (hr : r≤S) : deriv θ r=deriv θb r := by rw [hθD,hℓ0 r hr,mul_zero,add_zero]
  have hRange (r : ℝ) : 0≤θ r ∧ θ r≤a := by
    obtain ⟨h1,h2⟩ := continuumFixedRamp_range_pos (a:=R) (b:=2*R) (c:=4*η) (by positivity) r
    obtain ⟨h3,h4⟩ := continuumLogTransition_range S W r
    change 0≤θb r+(a-4*η)*ℓ r ∧ θb r+(a-4*η)*ℓ r≤a
    have h5 := mul_nonneg (sub_nonneg.mpr ha) h3
    have h6 := mul_le_of_le_one_right (sub_nonneg.mpr ha) h4
    change 0≤θb r at h1
    change θb r≤4*η at h2
    change 0≤ℓ r at h3
    change ℓ r≤1 at h4
    change 0≤(a-4*η)*ℓ r at h5
    change (a-4*η)*ℓ r≤a-4*η at h6
    exact ⟨by linarith,by linarith⟩
  have hθtail (r : ℝ) (hr : S*Real.exp W≤r) : θ r=a := by
    have hS' : S≤S*Real.exp W := le_mul_of_one_le_right hS0.le (Real.one_le_exp_iff.mpr hW.le)
    have hr' : 2*R≤r := hL.le.trans (hS.trans (hS'.trans hr))
    change θb r+(a-4*η)*ℓ r=a
    rw [hbTail r hr',show ℓ r=1 from continuumLogTransition_tail hS0 hW hr,mul_one]
    ring
  have hOuter0 (r : ℝ) (hr : r≥L) : 4*η≤θ r ∧ 0≤τ r ∧ τ r≤η ∧ |deriv θ r| * Real.sqrt r≤σ := by
    have hr0 : 0<r := (by linarith : 0<L).trans_le hr
    have hb := hbTail r (hL.le.trans hr)
    have hℓp := (continuumLogTransition_range S W r).1
    have hθlow : 4*η≤θ r := by
      change 4*η≤θb r+(a-4*η)*ℓ r
      rw [hb]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) hℓp)
    refine ⟨hθlow,?_⟩
    by_cases h : r≤S
    · have hd := (hDflat r h).trans (hbD1 r (hL.le.trans hr))
      have hσ0 : 0≤σ := (by positivity : 0≤η/Real.sqrt S).trans hσ
      unfold τ
      rw [hd,mul_zero,abs_zero,zero_mul]
      exact ⟨le_rfl,hη.le,hσ0⟩
    · have hrS : S≤r := (lt_of_not_ge h).le
      have hd := hθD r
      rw [hbD1 r (hL.le.trans hr),zero_add] at hd
      have hℓD : 0≤deriv ℓ r := (continuumLogTransition_mono hS0 hW).deriv_nonneg
      have hθD0 : 0≤deriv θ r := by rw [hd];exact mul_nonneg (sub_nonneg.mpr ha) hℓD
      have hτ0 : 0≤τ r := mul_nonneg hr0.le hθD0
      have h := continuumLogTransition_slope_bound hS0 hW hr0 hMd
      rw [abs_of_nonneg hℓD] at h
      have hτ1 : τ r≤η := by
        unfold τ
        rw [hd]
        calc
          _ = (a-4*η)*(r*deriv ℓ r) := by ring
          _ ≤ (a-4*η)*(M/W) := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha)
          _ ≤ η := by simpa [mul_div_assoc] using hOuter
      have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hr0
      have hEq : |deriv θ r| * Real.sqrt r=τ r/Real.sqrt r := by
        unfold τ
        rw [abs_of_nonneg hθD0]
        field_simp [hs.ne'];rw [Real.sq_sqrt hr0.le]
      rw [hEq]
      exact ⟨hτ0,hτ1,((div_le_div_of_nonneg_right hτ1 hs.le).trans
        (div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.2 hS0) (Real.sqrt_le_sqrt hrS))).trans hσ⟩
  have hτB (r : ℝ) : |τ r|≤1 := by
    by_cases hr : r<L
    · unfold τ
      rw [hDflat r (hr.le.trans hS)]
      exact hBase r
    · obtain ⟨_,hτ0,hτ1,_⟩ := hOuter0 r (le_of_not_gt hr)
      rw [abs_of_nonneg hτ0]
      linarith [Real.pi_lt_four]
  have hθB (r : ℝ) : |deriv θ r|≤1/R := by
    by_cases hr : r≤R
    · rw [hDflat r (by linarith),hbD0 r hr,abs_zero]
      positivity
    · have hr0 := hR.trans (lt_of_not_ge hr)
      have h := hτB r
      unfold τ at h
      rw [abs_mul,abs_of_nonneg hr0.le] at h
      apply (le_div_iff₀ hR).2
      nlinarith only [h,mul_le_mul_of_nonneg_right (lt_of_not_ge hr).le (abs_nonneg (deriv θ r))]
  have hβend : -Real.pi/2+2*η≤0 := by linarith [Real.pi_pos]
  have hP : 0≤P := by unfold P;positivity
  have hβD (r : ℝ) : |deriv β r|≤|-Real.pi/2+2*η| *M/(L-2*R) := continuumFixedRamp_deriv_bound hL hMd r
  have hD (r : ℝ) : |deriv θ r|+|deriv β r|≤P := add_le_add (hθB r) (hβD r)
  have hβflat (r : ℝ) (hr : r≤2*R) : β r=0 := continuumFixedRamp_left hL hr
  have hθflat (r : ℝ) (hr : r≤R) : θ r=0 := (hFlat r (by linarith)).trans (hbFlat r hr)
  have hθflatD (r : ℝ) (hr : r≤R) : deriv θ r=0 := (hDflat r (by linarith)).trans (hbD0 r hr)
  refine ⟨hP,hθ,hβ,measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable),hRange,hτB,hθflat,hFlat,hθtail,
    ?_,fun r=>(abs_sub _ _).trans (hD r),fun r _=>hD r,?_,?_,?_⟩
  · intro r hr
    rw [hθflat r hr.le,hβflat r (by linarith),hθflat 0 hR.le,hβflat 0 (by linarith)]
  · intro r hr
    by_cases hr' : r≤2*R
    · exact Or.inl ⟨hβflat r hr',hτB r⟩
    · have hd := (hDflat r (hr.le.trans hS)).trans (hbD1 r (le_of_not_ge hr'))
      exact Or.inr ⟨by unfold τ;rw [hd,mul_zero],
        (continuumFixedRamp_range_neg hβend r).1,(continuumFixedRamp_range_neg hβend r).2⟩
  · intro r hr
    exact ⟨hθflat r hr.le,by unfold τ;rw [hθflatD r hr.le,mul_zero],hβflat r (by linarith),
      hθflatD r hr.le,continuumFixedRamp_deriv_left hL (by linarith)⟩
  · intro r hr
    obtain ⟨h1,h2,h3,h4⟩ := hOuter0 r hr
    exact ⟨h1,(hRange r).2.trans ha',h2,h3,continuumFixedRamp_right hL hr,
      continuumFixedRamp_deriv_right hL hr,h4⟩

end MolecularGround

