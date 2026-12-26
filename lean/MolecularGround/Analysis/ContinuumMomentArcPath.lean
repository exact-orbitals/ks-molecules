module
public import MolecularGround.Analysis.ContinuumMomentEquality
open Set Filter Metric Complex MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumMomentRay (θ : ℝ → ℝ) (r : ℝ) : ℂ :=
  (r:ℂ)*Complex.exp ((θ r:ℂ)*Complex.I)

theorem continuumMomentRay_norm (θ : ℝ → ℝ) (r : ℝ) (hr : 0≤r) :
    ‖continuumMomentRay θ r‖=r := by
  unfold continuumMomentRay
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Complex.norm_exp]
  simp

theorem continuumMomentRay_continuous (θ : ℝ → ℝ) (hθ : Continuous θ) : Continuous (continuumMomentRay θ) := by
  unfold continuumMomentRay
  fun_prop

theorem continuumMomentAngle_distinct {a b : ℝ} (hab : a<b) (hb : b<a+2*Real.pi) :
    Complex.exp ((a:ℂ)*Complex.I)≠Complex.exp ((b:ℂ)*Complex.I) := by
  intro h
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have he := congrArg Complex.im hn
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,mul_one,add_re,add_im,
    Complex.intCast_re,Complex.intCast_im] at he
  have hpi : (2*(Real.pi:ℂ)).re=2*Real.pi := by norm_num [Complex.mul_re]
  rw [hpi] at he
  simp only [add_zero] at he
  have hp : 0<Real.pi := Real.pi_pos
  have hn0 : (n:ℝ)<0 := by nlinarith
  have hn1 : (-1:ℝ)<n := by nlinarith
  have hn0' : n<0 := by exact_mod_cast hn0
  have hn1' : -1<n := by exact_mod_cast hn1
  omega

theorem continuumMomentRay_common_angle (θ₀ θ₁ : ℝ → ℝ) (r : ℝ) (hr : 0<r)
    (hθ : |θ₀ r-θ₁ r|<2*Real.pi) (h : continuumMomentRay θ₀ r=continuumMomentRay θ₁ r) :
    θ₀ r=θ₁ r := by
  unfold continuumMomentRay at h
  have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact continuumMomentAngle_distinct hl (by linarith [(abs_lt.mp hθ).1]) h'
  · exact continuumMomentAngle_distinct hl (by linarith [(abs_lt.mp hθ).2]) h'.symm

def continuumMomentOuterAngle (θ₀ θ₁ : ℝ → ℝ) (a r : ℝ) : ℝ :=
  max (θ₀ r) (θ₁ r)+a*(min (θ₀ r) (θ₁ r)+2*Real.pi-max (θ₀ r) (θ₁ r))

theorem continuumMomentOuterAngle_between (θ₀ θ₁ : ℝ → ℝ) (a r : ℝ)
    (ha : 0<a) (ha1 : a<1) (hθ : |θ₀ r-θ₁ r|<2*Real.pi) :
    max (θ₀ r) (θ₁ r) < continuumMomentOuterAngle θ₀ θ₁ a r ∧
      continuumMomentOuterAngle θ₀ θ₁ a r < min (θ₀ r) (θ₁ r)+2*Real.pi := by
  have hGap : 0 < min (θ₀ r) (θ₁ r)+2*Real.pi-max (θ₀ r) (θ₁ r) := by
    rcases le_total (θ₀ r) (θ₁ r) with h | h
    · rw [min_eq_left h,max_eq_right h]
      linarith [(abs_lt.mp hθ).1]
    · rw [min_eq_right h,max_eq_left h]
      linarith [(abs_lt.mp hθ).2]
  unfold continuumMomentOuterAngle
  constructor
  · linarith [mul_pos ha hGap]
  · nlinarith [mul_pos (sub_pos.2 ha1) hGap]

/-- The outer-side arc is joined to the inner disc by an explicit
continuous path staying outside both radial curves. -/
theorem continuumMoment_outer_ray_not_on_arcs (θ₀ θ₁ : ℝ → ℝ) (R : ℝ) (hR : 0<R)
    (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi) (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (s : ℝ) (hs : 0 ≤ s) :
    continuumMomentRay (continuumMomentOuterAngle θ₀ θ₁ a) s ∉ continuumMomentArc (continuumMomentRay θ₀) R ∧
    continuumMomentRay (continuumMomentOuterAngle θ₀ θ₁ a) s ∉ continuumMomentArc (continuumMomentRay θ₁) R := by
  constructor
  · rintro ⟨r,hr,he⟩
    have hn := congrArg norm he
    rw [continuumMomentRay_norm _ r (hR.trans_le hr).le,continuumMomentRay_norm _ s hs] at hn
    subst r
    have h := continuumMomentOuterAngle_between θ₀ θ₁ a s ha ha1 (hθ s hr)
    have hl := (le_max_left (θ₀ s) (θ₁ s)).trans_lt h.1
    have hh := h.2.trans_le (add_le_add_left (min_le_left (θ₀ s) (θ₁ s)) _)
    unfold continuumMomentRay at he
    exact continuumMomentAngle_distinct hl hh (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hR.trans_le hr).ne') he)
  · rintro ⟨r,hr,he⟩
    have hn := congrArg norm he
    rw [continuumMomentRay_norm _ r (hR.trans_le hr).le,continuumMomentRay_norm _ s hs] at hn
    subst r
    have h := continuumMomentOuterAngle_between θ₀ θ₁ a s ha ha1 (hθ s hr)
    have hl := (le_max_right (θ₀ s) (θ₁ s)).trans_lt h.1
    have hh := h.2.trans_le (add_le_add_left (min_le_right (θ₀ s) (θ₁ s)) _)
    unfold continuumMomentRay at he
    exact continuumMomentAngle_distinct hl hh (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hR.trans_le hr).ne') he)

theorem continuumMomentTransform_eq_outer_ray (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (w₀ w₁ : ℝ → ℂ) (R : ℝ) (hR : 0<R) (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioi R))) (hw₁ : MemLp w₁ 2 (volume.restrict (Ioi R)))
    (hMom : ∀ m : ℕ,0 < m → (∫ r in Ioi R,w₀ r/(continuumMomentRay θ₀ r)^m)=(∫ r in Ioi R,w₁ r/(continuumMomentRay θ₁ r)^m))
    (a s : ℝ) (ha : 0<a) (ha1 : a<1) (hs : 0 ≤ s) :
    let z := continuumMomentRay (continuumMomentOuterAngle θ₀ θ₁ a) s
    continuumMomentTransform (continuumMomentRay θ₀) w₀ R z =
      continuumMomentTransform (continuumMomentRay θ₁) w₁ R z := by
  intro z
  let f := continuumMomentRay (continuumMomentOuterAngle θ₀ θ₁ a)
  let K := f '' Icc 0 s
  have hf : Continuous f := continuumMomentRay_continuous _ (by unfold continuumMomentOuterAngle;fun_prop)
  have hK : IsPreconnected K := isPreconnected_Icc.image f hf.continuousOn
  have h0 : (0:ℂ)∈K := by
    refine ⟨0,⟨le_rfl,hs⟩,?_⟩
    simp [f,continuumMomentRay]
  have hKA : K⊆(continuumMomentArc (continuumMomentRay θ₀) R)ᶜ := by
    rintro y ⟨r,hr,rfl⟩
    exact (continuumMoment_outer_ray_not_on_arcs θ₀ θ₁ R hR hθ a ha ha1 r hr.1).1
  have hKB : K⊆(continuumMomentArc (continuumMomentRay θ₁) R)ᶜ := by
    rintro y ⟨r,hr,rfl⟩
    exact (continuumMoment_outer_ray_not_on_arcs θ₀ θ₁ R hR hθ a ha ha1 r hr.1).2
  have hA := continuumMomentTransform_analytic _ w₀ R hR (continuumMomentRay_continuous _ hθ₀).continuousOn
    (fun r hr=>continuumMomentRay_norm _ r (hR.trans_le hr).le) hw₀
  have hB := continuumMomentTransform_analytic _ w₁ R hR (continuumMomentRay_continuous _ hθ₁).continuousOn
    (fun r hr=>continuumMomentRay_norm _ r (hR.trans_le hr).le) hw₁
  have hD := continuumMomentTransform_eq_on_disk _ _ w₀ w₁ R hR
    (continuumMomentRay_continuous _ hθ₀).continuousOn (continuumMomentRay_continuous _ hθ₁).continuousOn
    (fun r hr=>continuumMomentRay_norm _ r (hR.trans_le hr).le)
    (fun r hr=>continuumMomentRay_norm _ r (hR.trans_le hr).le) hw₀ hw₁ hMom
  have hE : continuumMomentTransform (continuumMomentRay θ₀) w₀ R=ᶠ[𝓝 (0:ℂ)]
      continuumMomentTransform (continuumMomentRay θ₁) w₁ R := by
    filter_upwards [ball_mem_nhds (0:ℂ) hR] with y hy
    exact hD hy
  exact (hA.mono hKA).eqOn_of_preconnected_of_eventuallyEq (hB.mono hKB) hK h0 hE ⟨s,⟨hs,le_rfl⟩,rfl⟩

end MolecularGround
