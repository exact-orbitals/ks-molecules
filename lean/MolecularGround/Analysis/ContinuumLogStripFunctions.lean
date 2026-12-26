module
public import MolecularGround.Analysis.ContinuumAnnulusLinkPointwise
public import MolecularGround.Analysis.ContinuumLogStrip
open Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The annular links give adjacent scalar holomorphic functions in
logarithmic radius, with identical values on their common strip. -/
theorem continuumLogStrip_functions
    (lo hi ε c δ M D a b : ℝ) (N : ℕ)
    (hlo : 0<lo) (hhi : 0<hi) (hε : 0<ε) (hε16 : ε ≤ 1/16)
    (hc : 0<c) (hc16 : c ≤ 1/16) (hstep : 8*|δ| < c*ε) (hab : a<b)
    (hFinal : continuumAnnulus (Real.exp a) (Real.exp b)⊆continuumAnnulusAt lo hi ε (N+1))
    (u : ℕ → R3 → ℂ) (G : ℕ → ContinuumComplexR3 → ℂ)
    (hU : ∀ n, ContinuousOn (u n) (continuumAnnulusAt lo hi ε n))
    (hLinks : ∀ n, ContinuumAnnulusLink (continuumAnnulusAt lo hi ε (n+1)) (fun y=>ε*‖y‖)
      c δ (M*D^(n+1)) (u n) (u (n+1)) (G n))
    (ω : R3) (hω : ‖ω‖=1) :
    let S := fun n : ℕ=>continuumLogStrip a b ((n:ℝ)*δ) (c*ε/4)
    let H := fun n z=>G n (continuumLogRay ω ((n:ℝ)*δ) z)
    (∀ n ≤ N, AnalyticOnNhd ℂ (H n) (S n) ∧ ∀ z∈S n,‖H n z‖ ≤ M*D^(n+1)) ∧
    (∀ n, n+1 ≤ N → EqOn (H n) (H (n+1)) (S n∩S (n+1))) := by
  intro S H
  have hgeom (n : ℕ) (hn : n ≤ N) (z : ℂ) (hz : z∈S n) :
      let y := Real.exp z.re • ω
      y∈continuumAnnulusAt lo hi ε (n+1) ∧
      continuumLogRay ω ((n:ℝ)*δ) z ∈ ball (realEmbed y) (c*(ε*‖y‖)) := by
    have h := continuumLogRay_ball ω hω c ε hc hc16 hε hε16 a b ((n:ℝ)*δ) z hz
    exact ⟨(continuumAnnulusAt_subset lo hi ε hlo hhi hε (Nat.succ_le_succ hn)) (hFinal h.1),h.2⟩
  have hA (n : ℕ) (hn : n ≤ N) : AnalyticOnNhd ℂ (H n) (S n) := by
    intro z hz
    have h := hgeom n hn z hz
    exact AnalyticAt.comp (f:=continuumLogRay ω ((n:ℝ)*δ))
      ((hLinks n).analytic _ (mem_iUnion.2 ⟨⟨_,h.1⟩,h.2⟩)) (continuumLogRay_analytic ω _ z)
  refine ⟨fun n hn=>⟨hA n hn,?_⟩,?_⟩
  · intro z hz
    obtain ⟨hy,hz'⟩ := hgeom n hn z hz
    exact (hLinks n).bound _ hy _ hz'
  · intro n hn
    have hn₀ : n ≤ N := Nat.le_of_succ_le hn
    have hδ : |δ|<c*ε/4 := by linarith [mul_pos hc hε]
    have hφ : ((n+1:ℕ):ℝ)*δ-(n:ℝ)*δ=δ := by push_cast;ring
    have hHor (z : ℂ) (hz : z∈S n∩S (n+1)) (hzI : z.im=((n+1:ℕ):ℝ)*δ) :
        H n z=H (n+1) z := by
      let y := Real.exp z.re • ω
      have hy := (hgeom (n+1) hn z hz.2).1
      change y∈continuumAnnulusAt lo hi ε ((n+1)+1) at hy
      have hnY : 0<‖y‖ := by
        unfold y
        rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,hω,mul_one]
        positivity
      have hsub : ball y (c*(ε*‖y‖))⊆continuumAnnulusAt lo hi ε (n+1) :=
        (ball_subset_ball (mul_le_of_le_one_left (by positivity) (by linarith))).trans
          (continuumAnnulusAt_ball_subset lo hi ε hlo hhi hε (by linarith) (n+1) y hy)
      have hCenter := (hLinks (n+1)).agreement_center (hU (n+1)) y hy
        (by positivity : 0<c*(ε*‖y‖)) hsub
      have hV := congrFun (hLinks n).turned y
      change G n (continuumLogRay ω ((n:ℝ)*δ) z)=G (n+1) (continuumLogRay ω (((n+1:ℕ):ℝ)*δ) z)
      rw [continuumLogRay_phase,continuumLogRay_phase,hzI,hφ,sub_self]
      simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
      exact hV.symm.trans hCenter
    let z₀ : ℂ := ((a+b)/2:ℝ)+((((n+1:ℕ):ℝ)*δ:ℝ):ℂ)*Complex.I
    have hzRe : z₀.re=(a+b)/2 := by simp [z₀,Complex.mul_re]
    have hzIm : z₀.im=((n+1:ℕ):ℝ)*δ := by simp [z₀,Complex.mul_im]
    have hz₀ : z₀∈S n∩S (n+1) := by
      change (a<z₀.re ∧ z₀.re<b ∧ |z₀.im-(n:ℝ)*δ|<c*ε/4) ∧
        (a<z₀.re ∧ z₀.re<b ∧ |z₀.im-((n+1:ℕ):ℝ)*δ|<c*ε/4)
      rw [hzRe,hzIm,hφ,sub_self,abs_zero]
      exact ⟨⟨by linarith,by linarith,hδ⟩,⟨by linarith,by linarith,by positivity⟩⟩
    have hOpen : IsOpen (S n∩S (n+1)) := (continuumLogStrip_open _ _ _ _).inter (continuumLogStrip_open _ _ _ _)
    have hConv : Convex ℝ (S n∩S (n+1)) := (continuumLogStrip_convex _ _ _ _).inter (continuumLogStrip_convex _ _ _ _)
    have hreal : ∀ᶠ t : ℝ in 𝓝 0, H n (z₀+(t:ℂ) • (1:ℂ))=H (n+1) (z₀+(t:ℂ) • (1:ℂ)) := by
      have hC : Continuous (fun t : ℝ=>z₀+(t:ℂ) • (1:ℂ)) := by fun_prop
      have h₀ : z₀+(0:ℝ) • (1:ℂ)=z₀ := by simp
      have hh : ∀ᶠ t : ℝ in 𝓝 0,z₀+(t:ℂ) • (1:ℂ) ∈ S n∩S (n+1) := by
        apply hC.continuousAt.preimage_mem_nhds
        simpa using hOpen.mem_nhds hz₀
      filter_upwards [hh] with t ht
      exact hHor _ ht (by simp [smul_eq_mul,hzIm])
    intro z hz
    have he : z₀+(z-z₀) • (1:ℂ)=z := by simp [smul_eq_mul]
    have h := continuumAnalytic_line_identity hConv ((hA n hn₀).mono inter_subset_left)
      ((hA (n+1) hn).mono inter_subset_right) z₀ 1 hz₀ hreal (z-z₀) (he.symm ▸ hz)
    simpa only [he] using h

end MolecularGround
