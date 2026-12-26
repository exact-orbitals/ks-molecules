module
public import MolecularGround.Analysis.ContinuumStretchedWeight
open Filter Set
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumPolynomialLogWeight (L : ℝ) (r : ℝ) : ℝ :=
  Real.smoothTransition ((r-L)/L)*Real.log (r/L)

theorem continuumPolynomialLogWeight_flat {L r : ℝ} (hL : 0<L) (hr : r ≤ L) :
    continuumPolynomialLogWeight L r=0 := by
  unfold continuumPolynomialLogWeight
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) hL.le),zero_mul]

theorem continuumPolynomialLogWeight_tail {L r : ℝ} (hL : 0<L) (hr : 2*L ≤ r) :
    continuumPolynomialLogWeight L r=Real.log (r/L) := by
  unfold continuumPolynomialLogWeight
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hL).2 (by linarith)),one_mul]

theorem continuumPolynomialLogWeight_nonneg {L : ℝ} (hL : 0<L) (r : ℝ) :
    0 ≤ continuumPolynomialLogWeight L r := by
  by_cases hr : r ≤ L
  · rw [continuumPolynomialLogWeight_flat hL hr]
  · unfold continuumPolynomialLogWeight
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.log_nonneg ((le_div_iff₀ hL).2 (by linarith)))

theorem continuumPolynomialLogWeight_contDiff {L : ℝ} (hL : 0<L) :
    ContDiff ℝ ∞ (continuumPolynomialLogWeight L) := by
  apply contDiff_iff_contDiffAt.2
  intro r
  by_cases hr : 0<r
  · have hD : ContDiffAt ℝ ∞ (fun x : ℝ=>Real.log (x/L)) r :=
      ((contDiff_id.div_const L).contDiffAt).log (div_ne_zero hr.ne' hL.ne')
    unfold continuumPolynomialLogWeight
    exact (Real.smoothTransition.contDiff.contDiffAt.comp r
      ((contDiff_id.sub contDiff_const).div_const L).contDiffAt).mul hD
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show r<L by linarith)] with t ht
    exact continuumPolynomialLogWeight_flat hL ht.le

theorem continuumPolynomialLogWeight_deriv {L r : ℝ} (hL : 0<L) (hr : 0<r) :
    deriv (continuumPolynomialLogWeight L) r =
      deriv Real.smoothTransition ((r-L)/L)/L*Real.log (r/L)+Real.smoothTransition ((r-L)/L)/r := by
  have hd := ((hasDerivAt_id r).sub_const L).div_const L
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs := (hCD.differentiable (by simp) ((r-L)/L)).hasDerivAt.comp r hd
  have hl := (Real.hasDerivAt_log (div_ne_zero hr.ne' hL.ne')).comp r ((hasDerivAt_id r).div_const L)
  have h := hs.mul hl
  have hh : HasDerivAt (continuumPolynomialLogWeight L) _ r := h
  rw [hh.deriv]
  simp only [Function.comp_apply,id_eq]
  field_simp [hL.ne',hr.ne']

theorem continuumPolynomialLogWeight_bounds {L M : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M)
    (hMd : ∀ t,|deriv Real.smoothTransition t| ≤ M) :
    (∀ r≥L, |deriv (continuumPolynomialLogWeight L) r| *Real.sqrt r  ≤  (2*M+1)/Real.sqrt L) ∧
    (∀ r≥0, Real.exp (continuumPolynomialLogWeight L r) ≤ 1+r) ∧
    ∀ r≥0,r*Real.exp (-continuumPolynomialLogWeight L r) ≤ 2*L := by
  have hL0 : 0<L := zero_lt_one.trans_le hL
  refine ⟨?_,?_,?_⟩
  · intro r hr
    have hr0 : 0<r := hL0.trans_le hr
    have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hr0
    have hsL : 0<Real.sqrt L := Real.sqrt_pos.2 hL0
    have hsr : Real.sqrt L ≤ Real.sqrt r := Real.sqrt_le_sqrt hr
    by_cases hTail : 2*L<r
    · have he : continuumPolynomialLogWeight L =ᶠ[𝓝 r] (fun t=>Real.log (t/L)) := by
        filter_upwards [lt_mem_nhds hTail] with t ht
        exact continuumPolynomialLogWeight_tail hL0 ht.le
      have hl := (Real.hasDerivAt_log (div_ne_zero hr0.ne' hL0.ne')).comp r ((hasDerivAt_id r).div_const L)
      have hl' : HasDerivAt (fun t=>Real.log (t/L)) _ r := hl
      rw [he.deriv_eq,hl'.deriv]
      have h₀ : (r/L)⁻¹*(1/L)=1/r := by field_simp [hL0.ne',hr0.ne']
      rw [h₀,abs_of_nonneg (by positivity : 0 ≤ 1/r)]
      have h₁ : 1/r*Real.sqrt r=(Real.sqrt r)⁻¹ := by
        field_simp [hr0.ne',hs.ne']
        exact Real.sq_sqrt hr0.le
      rw [h₁]
      calc
        _  ≤  (Real.sqrt L)⁻¹ := (inv_le_inv₀ hs hsL).2 hsr
        _  ≤  _ := by rw [←one_div];exact div_le_div_of_nonneg_right (by linarith) hsL.le
    · have hr2 : r ≤ 2*L := le_of_not_gt hTail
      let t := (r-L)/L
      have hT : |Real.smoothTransition t| ≤ 1 := by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
      have hlog0 : 0 ≤ Real.log (r/L) := Real.log_nonneg ((le_div_iff₀ hL0).2 (by linarith))
      have hlog1 : Real.log (r/L) ≤ 1 := (Real.log_le_sub_one_of_pos (div_pos hr0 hL0)).trans (by
        have h := (div_le_iff₀ hL0).2 hr2;linarith)
      rw [continuumPolynomialLogWeight_deriv hL0 hr0]
      have hh := abs_add_le (deriv Real.smoothTransition t/L*Real.log (r/L)) (Real.smoothTransition t/r)
      rw [abs_mul,abs_div,abs_of_nonneg hL0.le,abs_of_nonneg hlog0,abs_div,abs_of_nonneg hr0.le] at hh
      have hh' := mul_le_mul_of_nonneg_right hh hs.le
      have hsr2 : Real.sqrt r ≤ 2*Real.sqrt L := by
        nlinarith [Real.sq_sqrt hr0.le,Real.sq_sqrt hL0.le]
      have hterm1 : |deriv Real.smoothTransition t| / L*Real.log (r/L)*Real.sqrt r ≤ 2*M/Real.sqrt L := by
        have h₁ := mul_le_mul (div_le_div_of_nonneg_right (hMd t) hL0.le) hlog1 hlog0 (div_nonneg hM hL0.le)
        have h₂ := mul_le_mul h₁ hsr2 hs.le (by positivity : 0 ≤ M/L*1)
        have he : (M/L*1)*(2*Real.sqrt L)=2*M/Real.sqrt L := by
          field_simp [hL0.ne',hsL.ne'];nlinarith [Real.sq_sqrt hL0.le]
        exact h₂.trans_eq he
      have hterm2 : |Real.smoothTransition t| / r*Real.sqrt r ≤ 1/Real.sqrt L := by
        have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hr0.le) hs.le
        have he : 1/r*Real.sqrt r=1/Real.sqrt r := by
          field_simp [hr0.ne',hs.ne'];exact Real.sq_sqrt hr0.le
        rw [he] at h₁
        exact h₁.trans (one_div_le_one_div_of_le hsL hsr)
      exact hh'.trans (by rw [add_mul,add_div];exact add_le_add hterm1 hterm2)
  · intro r hr
    by_cases h : r ≤ L
    · rw [continuumPolynomialLogWeight_flat hL0 h,Real.exp_zero]
      linarith
    · have hR : L<r := lt_of_not_ge h
      have hlog : 0 ≤ Real.log (r/L) := Real.log_nonneg ((le_div_iff₀ hL0).2 (by linarith))
      have hμ : continuumPolynomialLogWeight L r ≤ Real.log (r/L) := by
        unfold continuumPolynomialLogWeight
        exact mul_le_of_le_one_left hlog (Real.smoothTransition.le_one _)
      calc
        _  ≤  Real.exp (Real.log (r/L)) := Real.exp_le_exp.mpr hμ
        _ = r/L := Real.exp_log (div_pos (hL0.trans hR) hL0)
        _  ≤  1+r := by have hh := div_le_self hr hL;linarith
  · intro r hr
    by_cases h : r ≤ 2*L
    · have hExp : Real.exp (-continuumPolynomialLogWeight L r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (continuumPolynomialLogWeight_nonneg hL0 r))
      exact (mul_le_of_le_one_right hr hExp).trans h
    · have hr0 : 0<r := by linarith
      rw [continuumPolynomialLogWeight_tail hL0 (le_of_not_ge h),Real.exp_neg,Real.exp_log (div_pos hr0 hL0)]
      have he : r*(r/L)⁻¹=L := by field_simp [hr0.ne',hL0.ne']
      rw [he]
      linarith

end MolecularGround
