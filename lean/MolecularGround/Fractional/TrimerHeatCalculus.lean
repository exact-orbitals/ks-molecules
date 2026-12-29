module

public import MolecularGround.Fractional.TrimerHeatResolvent
public import MolecularGround.Analysis.ContinuumThreshold

/-! Functional calculus of the positive inverse of the scalar Hamiltonian. -/

open MeasureTheory Filter Topology
open scoped CStarAlgebra InnerProductSpace NNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

def heatSymbol (t x : ℝ) := if t = 0 then 1 else expNegInvGlue (x/t)

variable {t r x : ℝ} {mol : Molecule}

theorem heatSymbol_continuous (t : ℝ) : Continuous (heatSymbol t) := by
  unfold heatSymbol
  by_cases ht : t = 0
  · simp [ht]; exact continuous_const
  simp only [ite_eq_right ht]
  exact (expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.div_const _)

private theorem heatSymbol_pos (ht : 0 ≤ t) (hx : 0 < x) :
    heatSymbol t x = Real.exp (-(t/x)) := by
  rcases ht.eq_or_lt with h | h
  · simp [heatSymbol, ← h]
  simp [heatSymbol, h.ne', expNegInvGlue, not_le.mpr (div_pos hx h)]

private theorem heatSymbol_zero (ht : 0 < t) : heatSymbol t 0 = 0 := by
  simp [heatSymbol, ht.ne',expNegInvGlue.zero]

theorem heatSymbol_bound (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ heatSymbol t x ∧ heatSymbol t x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | h
  · rcases ht.eq_or_lt with rfl | h
    · simp [heatSymbol]
    rw [heatSymbol_zero h]; simp
  rw [heatSymbol_pos ht h]
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp [div_nonneg ht hx])⟩

private theorem tangent (ht : 0 ≤ t) (hr : 0 ≤ r) (hx : 0 < x) :
    0 ≤ x * heatSymbol r x - x * heatSymbol t x + (r-t)*heatSymbol t x := by
  rw [heatSymbol_pos ht hx, heatSymbol_pos hr hx]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r/x) - -(t/x)))
    (Real.exp_pos (-(t/x))).le
  rw [← Real.exp_add, sub_add_cancel] at h
  field_simp at h
  linarith

private theorem heatSymbol_scale (ht : 0 < t) (hx : 0 < x) :
    t * heatSymbol t x ≤ x := by
  rw [heatSymbol_pos ht.le hx, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (t/x)
  field_simp at h
  linarith

private theorem heatSymbol_remainder (ht : 0 < t) (hr : t/2 ≤ r) (hx : 0 ≤ x) :
    |x * heatSymbol r x - x * heatSymbol t x + (r-t)*heatSymbol t x| ≤
      (2/t * |r-t|) * |r-t| := by
  have hp : 0 < r := by linarith
  rcases hx.eq_or_lt with rfl | h
  · rw [heatSymbol_zero hp, heatSymbol_zero ht]
    simp only [mul_zero, sub_zero, add_zero, abs_zero]
    positivity
  have h1 := tangent ht.le hp.le h
  have h2 := tangent hp.le ht.le h
  have h3 : (t/2)*heatSymbol r x ≤ x :=
    (mul_le_mul_of_nonneg_right hr (heatSymbol_bound hp.le h.le).1).trans (heatSymbol_scale hp h)
  have h4 : (t/2)*heatSymbol t x ≤ x := by
    linarith [heatSymbol_scale ht h]
  have hdiff : |heatSymbol t x - heatSymbol r x| ≤ 2/t * |r-t| := by
    apply le_of_mul_le_mul_left _ h
    rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, abs_le]
    constructor
    · have hh := mul_le_mul_of_nonneg_left (neg_le_abs (r-t)) (heatSymbol_bound hp.le h.le).1
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (r-t))]
    · have hh := mul_le_mul_of_nonneg_left (le_abs_self (r-t)) (heatSymbol_bound ht.le h.le).1
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg (r-t))]
  rw [abs_of_nonneg h1]
  calc
    _ ≤ (heatSymbol t x - heatSymbol r x)*(r-t) := by linarith
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; gcongr)

namespace HeatCalculus

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (B : G →L[ℂ] G) (hBpos : B.IsPositive)

def heat (t : ℝ) : G →L[ℂ] G := cfc (heatSymbol t) B

include hBpos

lemma spectrum_nonneg (hx : x ∈ spectrum ℝ B) : 0 ≤ x :=
  spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hBpos) hx

lemma heat_zero : heat B 0 = 1 := by
  rw [heat, show heatSymbol 0 = fun _ => 1 from by funext; simp [heatSymbol]]
  exact cfc_const_one ℝ B hBpos.isSelfAdjoint

lemma heat_bound (ht : 0 ≤ t) : ‖heat B t‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x hx
  obtain ⟨h,h'⟩ := heatSymbol_bound ht (spectrum_nonneg B hBpos hx)
  rwa [Real.norm_eq_abs, abs_of_nonneg h]

lemma heat_add (ht : 0 ≤ t) (hr : 0 ≤ r) : heat B (t+r) = heat B t * heat B r := by
  unfold heat
  rw [← cfc_mul _ _ _ (heatSymbol_continuous _).continuousOn
    (heatSymbol_continuous _).continuousOn]
  apply cfc_congr
  intro x hx
  dsimp only
  rcases (spectrum_nonneg B hBpos hx).eq_or_lt with rfl | h
  · rcases ht.eq_or_lt with rfl | ht
    · simp [heatSymbol]
    rw [heatSymbol_zero ht, heatSymbol_zero (by linarith : 0 < t+r), zero_mul]
  rw [heatSymbol_pos (add_nonneg ht hr) h, heatSymbol_pos ht h, heatSymbol_pos hr h,
    add_div, neg_add, Real.exp_add]

lemma heat_comm (t : ℝ) : B * heat B t = heat B t * B := by
  have hB := hBpos.isSelfAdjoint
  have hc := (heatSymbol_continuous t).continuousOn (s := spectrum ℝ B)
  have h₁ := cfc_mul (fun x : ℝ => x) (heatSymbol t) B continuousOn_id hc
  have h₂ := cfc_mul (heatSymbol t) (fun x : ℝ => x) B hc continuousOn_id
  simp only [cfc_id' ℝ B hB] at h₁ h₂
  exact h₁.symm.trans ((cfc_congr fun _ _ => mul_comm _ _).trans h₂)

lemma heat_mul_bound (ht : 0 ≤ t) : ‖B * heat B t - B‖ ≤ t := by
  have hB := hBpos.isSelfAdjoint
  have hc := (heatSymbol_continuous t).continuousOn (s := spectrum ℝ B)
  have he := cfc_sub (fun x => x * heatSymbol t x) (fun x => x) B
    (continuousOn_id.mul hc) continuousOn_id
  rw [cfc_mul (fun x => x) (heatSymbol t) B continuousOn_id hc, cfc_id' _ _ hB] at he
  unfold heat
  rw [← he]
  refine norm_cfc_le ht fun y hy => ?_
  rw [Real.norm_eq_abs, abs_le]
  rcases (spectrum_nonneg B hBpos hy).eq_or_lt with rfl | h
  · simp [ht]
  have hh := tangent le_rfl ht h
  simp only [heatSymbol, ↓reduceIte, sub_zero, mul_one] at hh
  constructor
  · unfold heatSymbol
    linarith
  · linarith [mul_le_mul_of_nonneg_left (heatSymbol_bound ht h.le).2 h.le]

lemma heat_mul_deriv (ht : 0 < t) :
    HasDerivAt (fun r => B * heat B r) (-heat B t) t := by
  have hB := hBpos.isSelfAdjoint
  have hc (u : ℝ) := (heatSymbol_continuous u).continuousOn (s := spectrum ℝ B)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [lt_mem_nhds (by linarith : t/2 < t),
    Metric.ball_mem_nhds t (show 0 < ε*t/2 by positivity)] with r hr hd
  have hd' : 2/t * |r-t| ≤ ε := by
    rw [Metric.mem_ball, Real.dist_eq] at hd
    field_simp; linarith
  rw [smul_neg, sub_neg_eq_add, Real.norm_eq_abs]
  have he := cfc_add B (fun x => x * heatSymbol r x - x * heatSymbol t x)
    (fun x => (r-t) • heatSymbol t x)
    ((continuousOn_id.mul (hc r)).sub (continuousOn_id.mul (hc t))) ((hc t).const_smul (r-t))
  rw [cfc_sub (fun x => x * heatSymbol r x) (fun x => x * heatSymbol t x) B (continuousOn_id.mul (hc r)) (continuousOn_id.mul (hc t)),
      cfc_mul (fun x => x) _ B continuousOn_id (hc r), cfc_mul (fun x => x) _ B continuousOn_id (hc t),
      cfc_id' _ _ hB, cfc_smul (r-t) (heatSymbol t) B (hc t)] at he
  unfold heat
  rw [← he]
  refine norm_cfc_le (by positivity) fun y hy => ?_
  rw [Real.norm_eq_abs]
  exact (heatSymbol_remainder ht (le_of_lt hr) (spectrum_nonneg B hBpos hy)).trans
    (mul_le_mul_of_nonneg_right hd' (abs_nonneg _))


lemma heat_range (ht : 0 < t) : ∃ W : G →L[ℂ] G, B * W = heat B t := by
  let f := fun x : ℝ => ((x/t)⁻¹ * expNegInvGlue (x/t)) / t
  have hf : Continuous f := by
    simpa [f,Function.comp_def] using
      ((expNegInvGlue.continuous_polynomial_eval_inv_mul Polynomial.X).comp
        (continuous_id.div_const t)).div_const t
  refine ⟨cfc f B, ?_⟩
  have h := cfc_mul (fun x : ℝ => x) f B continuousOn_id hf.continuousOn
  rw [cfc_id' ℝ B hBpos.isSelfAdjoint] at h
  rw [← h, heat]
  apply cfc_congr
  intro y _
  by_cases hy : y = 0
  · simp [hy,heatSymbol_zero ht]
  simp only [f, heatSymbol, ite_eq_right ht.ne']
  field_simp

lemma heat_deriv (ht : 0 < t) :
    ∃ W : G →L[ℂ] G, B * W = heat B t ∧ HasDerivAt (heat B) (-W) t := by
  obtain ⟨W,hW⟩ := heat_range B hBpos (half_pos ht)
  have h (r : ℝ) (hr : t/2 < r) : B * heat B (r-t/2) * W = heat B r := by
    rw [heat_comm B hBpos, mul_assoc, hW, ← heat_add B hBpos (by linarith) (half_pos ht).le,
      sub_add_cancel]
  refine ⟨heat B (t-t/2) * W, by rw [← mul_assoc, h t (by linarith)], ?_⟩
  have he := ((heat_mul_deriv B hBpos (by linarith : 0 < t-t/2)).scomp t
    ((hasDerivAt_id' t).sub_const (t/2))).mul_const W
  rw [one_smul, neg_mul] at he
  exact he.congr_of_eventuallyEq ((lt_mem_nhds (show t/2 < t by linarith) : _).mono
    fun r hr => (h r hr).symm)


lemma heat_tendsto (hinj : Function.Injective B) (v : G) :
    Tendsto (fun t => heat B t v) (𝓝[≥] 0) (𝓝 v) := by
  have h₀ := continuum_denseRange_of_selfAdjoint_injective B hBpos.isSelfAdjoint hinj
  have h : Tendsto (fun t => (heat B t - 1) v) (𝓝[≥] 0) (𝓝 0) := by
    refine strong_zero_of_denseRange B h₀ (fun t => heat B t - 1) 2 (by norm_num) ?_ ?_ v
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h₁ := heat_bound B hBpos (le_refl (0:ℝ))
      rw [heat_zero B hBpos] at h₁
      exact (norm_sub_le _ _).trans (by linarith [heat_bound B hBpos ht])
    intro u
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => t * ‖u‖) (𝓝[≥] 0) (𝓝 0) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[≥] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const ‖u‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he : (heat B t - 1) (B u) = (B * heat B t - B) u := by
      rw [heat_comm B hBpos]
      rfl
    rw [he]
    exact ((B * heat B t - B).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (heat_mul_bound B hBpos ht) (norm_nonneg _))
  simpa using h.add_const v

lemma heat_continuous (hinj : Function.Injective B) (v : G) :
    ContinuousOn (fun t => heat B t v) (Set.Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht
  · unfold ContinuousWithinAt
    simp only [heat_zero B hBpos, one_apply_eq_self]
    exact heat_tendsto B hBpos hinj v
  obtain ⟨_,_,h⟩ := heat_deriv B hBpos ht
  exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt

end HeatCalculus
end MolecularGround.Fractional.Trimer
