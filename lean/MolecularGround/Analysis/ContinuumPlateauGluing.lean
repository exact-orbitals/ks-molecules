module

public import MolecularGround.Analysis.ContinuumAnalyticLineIdentity

open MeasureTheory Filter Set Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

def continuumRealPart (y : ContinuumComplexR3) : R3 := WithLp.toLp 2 (fun i => (y i).re)
def continuumImagPart (y : ContinuumComplexR3) : R3 := WithLp.toLp 2 (fun i => (y i).im)

theorem continuumComplex_decompose (y : ContinuumComplexR3) :
    continuumRealEmbed (continuumRealPart y)+Complex.I • continuumRealEmbed (continuumImagPart y)=y := by
  ext i
  apply Complex.ext <;> simp [continuumRealEmbed,continuumRealPart,continuumImagPart,Complex.mul_re,Complex.mul_im]

theorem continuumRealPart_dist_le (y : ContinuumComplexR3) (x : R3) :
    dist (continuumRealEmbed (continuumRealPart y)) (continuumRealEmbed x) ≤
      dist y (continuumRealEmbed x) := by
  rw [dist_eq_norm,dist_eq_norm,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i hi
  change ‖((y i).re:ℂ)-(x i:ℂ)‖^2≤‖y i-(x i:ℂ)‖^2
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  nlinarith [sq_nonneg (y i).im]

/-- Overlapping complex balls centered on the real slice: two
holomorphic continuations of the same a.e. real function agree everywhere
on the overlap. No uniqueness assumption on the weak representative. -/
theorem continuumPlateau_overlap (x₁ x₂ : R3) (s₁ s₂ : ℝ)
    (u : R3→ℂ) {F G : ContinuumComplexR3→ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (continuumRealEmbed x₁) s₁))
    (hG : AnalyticOnNhd ℂ G (ball (continuumRealEmbed x₂) s₂))
    (hf : ∀ᵐ x, x∈ball x₁ s₁ → u x=F (continuumRealEmbed x))
    (hg : ∀ᵐ x, x∈ball x₂ s₂ → u x=G (continuumRealEmbed x)) :
    EqOn F G (ball (continuumRealEmbed x₁) s₁ ∩ ball (continuumRealEmbed x₂) s₂) := by
  let U := ball (continuumRealEmbed x₁) s₁ ∩ ball (continuumRealEmbed x₂) s₂
  let V := ball x₁ s₁ ∩ ball x₂ s₂
  have hemb (x : R3) : realEmbed x=continuumRealEmbed x := rfl
  have hd (x y : R3) : dist (continuumRealEmbed x) (continuumRealEmbed y)=dist x y := by
    rw [← hemb,← hemb,realEmbed_dist]
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hfC : ContinuousOn (fun x : R3 => F (continuumRealEmbed x)) V := by
    apply hF.continuousOn.comp realEmbed.continuous.continuousOn
    intro x hx
    change dist (continuumRealEmbed x) (continuumRealEmbed x₁)<s₁
    rw [hd]; exact hx.1
  have hgC : ContinuousOn (fun x : R3 => G (continuumRealEmbed x)) V := by
    apply hG.continuousOn.comp realEmbed.continuous.continuousOn
    intro x hx
    change dist (continuumRealEmbed x) (continuumRealEmbed x₂)<s₂
    rw [hd]; exact hx.2
  have hEq : EqOn (fun x => F (continuumRealEmbed x)) (fun x => G (continuumRealEmbed x)) V := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=V) _ hV hfC hgC
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [hf,hg] with x hx hy hz
    rw [← hx hz.1,← hy hz.2]
  intro y hy
  let x := continuumRealPart y
  let v := continuumImagPart y
  have hX : continuumRealEmbed x∈U := ⟨lt_of_le_of_lt (continuumRealPart_dist_le y x₁) hy.1,
    lt_of_le_of_lt (continuumRealPart_dist_le y x₂) hy.2⟩
  have hx : x∈V := by
    refine ⟨?_,?_⟩
    · change dist x x₁<s₁
      rw [← hd x x₁]
      exact hX.1
    · change dist x x₂<s₂
      rw [← hd x x₂]
      exact hX.2
  have hReal : ∀ᶠ t : ℝ in 𝓝 0, F (continuumRealEmbed x+(t:ℂ) • continuumRealEmbed v)=
      G (continuumRealEmbed x+(t:ℂ) • continuumRealEmbed v) := by
    have hC : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝 0, x+t • v∈V := by
      apply hC.continuousAt.preimage_mem_nhds
      simpa using hV.mem_nhds hx
    filter_upwards [ht] with t ht
    have he : continuumRealEmbed (x+t • v)=continuumRealEmbed x+(t:ℂ) • continuumRealEmbed v := by
      ext i
      simp [continuumRealEmbed,Complex.real_smul]
    rw [←he]
    exact hEq ht
  have hFc : AnalyticOnNhd ℂ F U := fun z hz => hF z hz.1
  have hGc : AnalyticOnNhd ℂ G U := fun z hz => hG z hz.2
  have hConv : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  have hy' : continuumRealEmbed x+Complex.I • continuumRealEmbed v∈U := by
    rw [continuumComplex_decompose y]
    exact hy
  have h := continuumAnalytic_line_identity hConv hFc hGc _ _ hX hReal Complex.I hy'
  simpa only [x,v,continuumComplex_decompose] using h

end MolecularGround
