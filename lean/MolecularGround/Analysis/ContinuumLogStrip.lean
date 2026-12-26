module
public import MolecularGround.Analysis.ContinuumAnnulusIteration
open Set Metric Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumLogStrip (a b φ w : ℝ) : Set ℂ :=
  {z | a<z.re ∧ z.re<b ∧ |z.im-φ|<w}

theorem continuumLogStrip_open (a b φ w : ℝ) : IsOpen (continuumLogStrip a b φ w) := by
  have hA : IsOpen {z : ℂ | a<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hB : IsOpen {z : ℂ | z.re<b} := isOpen_lt Complex.continuous_re continuous_const
  have hC : IsOpen {z : ℂ | |z.im-φ|<w} := isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const
  exact hA.inter (hB.inter hC)

theorem continuumLogStrip_convex (a b φ w : ℝ) : Convex ℝ (continuumLogStrip a b φ w) := by
  intro x hx y hy p q hp hq hpq
  change a<(p • x+q • y).re ∧ (p • x+q • y).re<b ∧ |(p • x+q • y).im-φ|<w
  have hx' : a<x.re ∧ x.re<b ∧ |x.im-φ|<w := hx
  have hy' : a<y.re ∧ y.re<b ∧ |y.im-φ|<w := hy
  rw [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_re,Complex.smul_im,Complex.smul_im]
  simp only [smul_eq_mul]
  have h := abs_lt.mp hx'.2.2
  have h' := abs_lt.mp hy'.2.2
  have hlin (r s t : ℝ) (hr : r<t) (hs : s<t) : p*r+q*s<t := by
    rcases hp.eq_or_lt with hp0|hp0
    · have hq1 : q=1 := by linarith
      rw [←hp0,hq1,zero_mul,one_mul,zero_add];exact hs
    · have h1 := mul_lt_mul_of_pos_left hr hp0
      have h2 := mul_le_mul_of_nonneg_left hs.le hq
      calc
        _ < p*t+q*t := add_lt_add_of_lt_of_le h1 h2
        _ = t := by rw [←add_mul,hpq,one_mul]
  have hlow (r s t : ℝ) (hr : t<r) (hs : t<s) : t<p*r+q*s := by
    have hh := hlin (-r) (-s) (-t) (by linarith) (by linarith)
    linarith
  refine ⟨hlow _ _ _ hx'.1 hy'.1,hlin _ _ _ hx'.2.1 hy'.2.1,abs_lt.mpr ⟨?_,?_⟩⟩
  · have hh := hlow x.im y.im (φ-w) (by linarith [h.1]) (by linarith [h'.1])
    linarith
  · have hh := hlin x.im y.im (φ+w) (by linarith [h.2]) (by linarith [h'.2])
    linarith

def continuumLogRay (ω : R3) (φ : ℝ) (z : ℂ) : ContinuumComplexR3 :=
  Complex.exp (z-(φ:ℂ)*Complex.I) • realEmbed ω

theorem continuumLogRay_analytic (ω : R3) (φ : ℝ) (z : ℂ) :
    AnalyticAt ℂ (continuumLogRay ω φ) z := by
  unfold continuumLogRay
  fun_prop

theorem continuumLogRay_phase (ω : R3) (φ : ℝ) (z : ℂ) :
    continuumLogRay ω φ z =
      Complex.exp (((z.im-φ:ℝ):ℂ)*Complex.I) • realEmbed (Real.exp z.re • ω) := by
  unfold continuumLogRay
  have he : z-(φ:ℂ)*Complex.I=(z.re:ℂ)+(((z.im-φ:ℝ):ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,mul_smul]
  change ((Real.exp z.re:ℝ):ℂ) • (Complex.exp (((z.im-φ:ℝ):ℂ)*Complex.I) • continuumRealEmbed ω)=
    Complex.exp (((z.im-φ:ℝ):ℂ)*Complex.I) • continuumRealEmbed (Real.exp z.re • ω)
  rw [continuumRealEmbed_smul,smul_comm]

theorem continuumLogRay_ball (ω : R3) (hω : ‖ω‖=1)
    (c ε : ℝ) (hc : 0<c) (hc16 : c ≤ 1/16) (hε : 0<ε) (hε16 : ε ≤ 1/16)
    (a b φ : ℝ) (z : ℂ) (hz : z∈continuumLogStrip a b φ (c*ε/4)) :
    let y := Real.exp z.re • ω
    y∈continuumAnnulus (Real.exp a) (Real.exp b) ∧
    continuumLogRay ω φ z ∈ ball (realEmbed y) (c*(ε*‖y‖)) := by
  intro y
  have hz' : a<z.re ∧ z.re<b ∧ |z.im-φ|<c*ε/4 := hz
  have hy : ‖y‖=Real.exp z.re := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,hω,mul_one]
  have hypos : 0<‖y‖ := hy.symm ▸ Real.exp_pos _
  refine ⟨⟨by rw [hy];exact Real.exp_lt_exp.mpr hz'.1,by rw [hy];exact Real.exp_lt_exp.mpr hz'.2.1⟩,?_⟩
  rw [continuumLogRay_phase]
  have hce : c*ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hc16 hε.le]
  have hδ : |z.im-φ| ≤ 1 := by linarith
  apply continuumRotation_mem_plateauBall y hδ
  have h := mul_lt_mul_of_pos_right hz'.2.2 hypos
  nlinarith [mul_pos (mul_pos hc hε) hypos]

end MolecularGround
