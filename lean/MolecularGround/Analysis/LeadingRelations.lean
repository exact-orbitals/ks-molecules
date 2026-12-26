module

public import MolecularGround.Analysis.LeadingDerivative
public import MolecularGround.Analysis.LeadingBalance

/-!
# Relations between the leading moments of the words

Let all words have no moments of an order below `N`. For a word `u` in the level `b` with the
derivative `D = ζ · ∇u`, the functions `U_c = D - (b + c) (h + c)⁻¹ D` are small: they solve
`(h + c) U_c = (∂V/∂ζ) u`. This gives two relations between the leading coefficients.

* A linear relation at the order `N` that holds for all words stays true when every monomial gets
  one more factor `ξ` and the coefficient is divided by the degree (`leadingMoment_closed`).
* The leading coefficient of the source is zero for the monomials `ξ^m` and `ξ^m t` of an order
  below `N` (`leadingMoment_balance`).
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r b c₁ : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {u D S : R3 → ℂ} {cb : ℕ → ℝ} {W : ℝ → R3 → ℂ}

/-- An eigenfunction `u` with its derivative `D` and the solutions `W_c` of `(h + c) W_c = D`, all
without moments of an order below `N`. -/
structure IsDerivativeFamily (mol : Molecule) (𝓕 : Frame) (r : ℝ) (V : R3 → ℝ) (N : ℕ → ℕ) (b : ℝ)
    (u D : R3 → ℂ) (c₁ : ℝ) (W : ℝ → R3 → ℂ) : Prop where
  zero : IsLevelZero mol 𝓕 r mol.originCharge V N b u
  memLp_ξ : MemLp (fun y => 𝓕.ξ y * u y) 2 volume
  memLp : MemLp D 2 volume
  solves_ξ : SolvesNear mol.originCharge V r (fun y => 𝓕.ξ y * u y)
    fun y => b * (𝓕.ξ y * u y) + (-1) * D y
  solves : SolvesNear mol.originCharge V r D fun y => potentialSlope 𝓕 mol y * u y + b * D y
  pos : 0 < c₁
  resolvent : ∀ c ≥ c₁, SolvesNear mol.originCharge V r (W c) (fun y => D y + (-c : ℂ) * W c y) ∧
    MemLp (W c) 2 volume ∧ l2Norm (W c) ≤ 2 / c * l2Norm D ∧ VanishesBelow 𝓕 r N (W c)

namespace IsDerivativeFamily

variable (hE : HasNucleusExpansion mol 𝓕 r V v S w cb) (hN : IsWeight N)
  (h : IsDerivativeFamily mol 𝓕 r V N b u D c₁ W)
include hE h

lemma memLp_S : MemLp (fun y => S y * u y) 2 volume := by
  obtain ⟨B, hB⟩ := hE.bounded
  exact h.zero.memLp.of_le_mul (c := B)
    (hE.measurable.aestronglyMeasurable.mul h.zero.memLp.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_mul]; gcongr; exact hB y)

omit h in
lemma source_congr : ∀ᵐ y, ‖y‖ ≤ r → S y * u y + (-mol.originCharge : ℂ) * poleSource 𝓕 u y =
    potentialSlope 𝓕 mol y * u y :=
  ae_of_all _ fun _ hy => (hE.source_eq hy).symm

lemma integrableOn_source : IntegrableOn (fun y => potentialSlope 𝓕 mol y * u y)
    (Metric.closedBall 0 r) volume := by
  refine ((integrableOn_ball (h.memLp_S hE)).add
    ((h.zero.integrableOn_pole).const_mul (-mol.originCharge : ℂ))).congr_fun
      (fun y hy => (hE.source_eq (by simpa using hy)).symm) Metric.isClosed_closedBall.measurableSet

lemma moment_source (i j k q : ℕ) (κ : ℝ) :
    moment 𝓕 r (fun y => potentialSlope 𝓕 mol y * u y) i j k (q + 1) κ =
      moment 𝓕 r (fun y => S y * u y) i j k (q + 1) κ -
        mol.originCharge * moment 𝓕 r (poleSource 𝓕 u) i j k (q + 1) κ := by
  rw [← moment_congr hE.expansion.pos (source_congr hE), moment_succ_add_mul hE.expansion.pos
    (integrableOn_ball (h.memLp_S hE)) (h.zero.integrableOn_pole)]
  ring

include hN

/-- The size of the moments of the source. -/
lemma source_isBigO (i j k q : ℕ) :
    moment 𝓕 r (fun y => potentialSlope 𝓕 mol y * u y) i j k (q + 1) =O[atTop] fun κ : ℝ =>
      κ ^ (-(naturalSize N i k q - 1 + 1)) := by
  obtain ⟨l, hl⟩ := h.zero.exists_tendsto_pole hE.expansion hN i j k q
  have h1 := tendsto_pow_mul_of_le (show momentExponent N i k q < momentExponent N i k (q + 1) by
    unfold momentExponent; omega) (h.zero.tendsto_moment_mul hE.expansion hN hE.measurable
      hE.bounded hE.slope_expansion i j k (q + 1) le_rfl)
  have h2 := isBigO_of_tendsto_pow_mul ((h1.sub (hl.const_mul (mol.originCharge : ℂ))).congr
    fun κ => (by rw [h.moment_source hE]; ring : _ = (κ : ℂ) ^ momentExponent N i k q *
      moment 𝓕 r (fun y => potentialSlope 𝓕 mol y * u y) i j k (q + 1) κ))
  convert h2 using 3
  simp only [naturalSize, momentExponent]
  push_cast
  ring

/-- The functions `U_c = D - (b + c) W_c`. -/
theorem isShiftedFamily : IsShiftedFamily 𝓕 r mol.originCharge V N
    (fun y => potentialSlope 𝓕 mol y * u y) 1 (5 * l2Norm D + 1) (max c₁ |b|)
      fun c y => D y + (-(b + c) : ℂ) * W c y := by
  obtain ⟨B, hB⟩ := hE.expansion.bounded
  have hc1 : ∀ c ≥ max c₁ |b|, c ≥ c₁ := fun c hc => (le_max_left _ _).trans hc
  refine ⟨by norm_num, by linarith [l2Norm_nonneg D], h.pos.trans_le (le_max_left _ _),
    h.integrableOn_source hE, h.source_isBigO hE hN, fun c hc => ?_, fun c hc h1 => ?_,
      fun c hc => ?_, fun c hc => ?_⟩
  · exact h.memLp.add ((h.resolvent c (hc1 c hc)).2.1.const_mul _)
  · have hc0 : 0 < c := h.pos.trans_le (hc1 c hc)
    have h2 : √(2 * c) * ((5 * l2Norm D + 1) * √(2 * c) ^ (-1 : ℝ)) = 5 * l2Norm D + 1 := by
      have : 0 < √(2 * c) := by positivity
      rw [Real.rpow_neg_one]
      field_simp
    have h3 : ‖(-(b + c) : ℂ)‖ ≤ 2 * c := by
      rw [norm_neg, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      have h4 := abs_add_le b c
      rw [abs_of_pos hc0] at h4
      linarith [(le_max_right _ _).trans hc]
    rw [h2]
    calc _ ≤ l2Norm D + ‖(-(b + c) : ℂ)‖ * l2Norm (W c) :=
          l2Norm_add_mul_le h.memLp (h.resolvent c (hc1 c hc)).2.1 _
      _ ≤ l2Norm D + 2 * c * (2 / c * l2Norm D) := by
          gcongr
          · exact l2Norm_nonneg _
          · exact (h.resolvent c (hc1 c hc)).2.2.1
      _ = 5 * l2Norm D := by field_simp; ring
      _ ≤ _ := by linarith
  · refine (SolvesNear.add_smul hE.expansion.pos hE.expansion.measurable hB h.solves
      (h.resolvent c (hc1 c hc)).1 h.memLp (h.resolvent c (hc1 c hc)).2.1
      ((h.integrableOn_source hE).add (integrableOn_ball (h.memLp.const_mul _)))
      ((integrableOn_ball h.memLp).add (integrableOn_ball
        ((h.resolvent c (hc1 c hc)).2.1.const_mul _))) _).congr (ae_of_all _ fun y _ => rfl)
      (ae_of_all _ fun y _ => ?_)
    ring
  · refine VanishesBelow.add_mul hE.expansion.pos (fun i j k hX => ?_)
      (h.resolvent c (hc1 c hc)).2.2.2 h.memLp (h.resolvent c (hc1 c hc)).2.1 _
    simpa [hX.ne] using h.zero.tendsto_nullDerivative hE.expansion hN h.memLp_ξ h.memLp
      h.solves_ξ (i := i) hX.le

/-- **One more factor `ξ`.** A linear relation between the homogeneous parts of the order `N` that
holds for the functions `W_c` gives a relation between the leading coefficients of `u`. -/
theorem leadingMoment_closed {s : Finset (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ → ℂ}
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2)
    (hW : ∀ c ≥ c₁, Tendsto (limitSum 𝓕 r s a (W c)) atTop (𝓝 0)) :
    ∑ x ∈ s, a x * (leadingMoment 𝓕 r N u (x.1 + 1) x.2.1 x.2.2 0 /
      (2 * (x.1 + x.2.1 + x.2.2 + 1))) = 0 := by
  have hU := h.isShiftedFamily hE hN
  set U : ℝ → R3 → ℂ := fun c y => D y + (-(b + c) : ℂ) * W c y
  have hD : Tendsto (limitSum 𝓕 r s a D) atTop (𝓝 (∑ x ∈ s, a x *
      (leadingMoment 𝓕 r N u (x.1 + 1) x.2.1 x.2.2 0 / (2 * (x.1 + x.2.1 + x.2.2 + 1))))) := by
    refine tendsto_finsetSum _ fun x hx => Tendsto.const_mul _ ?_
    simpa [hs x hx] using h.zero.tendsto_nullDerivative hE.expansion hN h.memLp_ξ h.memLp
      h.solves_ξ (i := x.1) (hs x hx).le
  set L := ∑ x ∈ s, a x *
      (leadingMoment 𝓕 r N u (x.1 + 1) x.2.1 x.2.2 0 / (2 * (x.1 + x.2.1 + x.2.2 + 1)))
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have h2 : ∀ x ∈ s, ∃ c₂, ∀ c ≥ c₂, ∃ T : ℂ, Tendsto (fun κ : ℝ =>
      κ ^ (2 * ((x.1 : ℝ) + x.2.1 + x.2.2 + 1)) • moment 𝓕 r (U c) x.1 x.2.1 x.2.2 0 κ) atTop
        (𝓝 T) ∧ ‖T‖ ≤ ε / (∑ x ∈ s, ‖a x‖ + 1) := fun x hx =>
    hU.exists_limit hE.expansion hN (hs x hx) (by positivity)
  choose! c₂ h2 using h2
  set c := max c₁ (∑ x ∈ s, |c₂ x|)
  have h3 : ∀ x ∈ s, c ≥ c₂ x := fun x hx => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun x => |c₂ x|) (fun _ _ => abs_nonneg _) hx).trans
      (le_max_right _ _))
  choose! T hT hTn using fun x (hx : x ∈ s) => h2 x hx c (h3 x hx)
  have h4 : Tendsto (limitSum 𝓕 r s a (U c)) atTop
      (𝓝 (∑ x ∈ s, a x * T x)) := tendsto_finsetSum _ fun x hx => (hT x hx).const_mul _
  have h5 := hD.add ((hW c (le_max_left _ _)).const_mul (-(b + c) : ℂ))
  rw [mul_zero, add_zero] at h5
  rw [tendsto_nhds_unique (h5.congr fun κ => (limitSum_add_mul hE.expansion.pos h.memLp
    (h.resolvent c (le_max_left _ _)).2.1 _ κ).symm) h4]
  calc _ ≤ ∑ x ∈ s, ‖a x‖ * (ε / (∑ x ∈ s, ‖a x‖ + 1)) := norm_sum_le_of_le _ fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hTn x hx) (norm_nonneg _)
    _ = (∑ x ∈ s, ‖a x‖) / (∑ x ∈ s, ‖a x‖ + 1) * ε := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).2 (by linarith)) hε.le
    _ = ε := one_mul ε

/-- **The leading coefficient of the source is zero** for the monomials `ξ^m` and `ξ^m t` of an
order below `N`. -/
theorem leadingMoment_balance (m : ℕ) {k : ℕ} (hk : k < 2) (hkN : k < N k) {K : ℕ}
    (hK : momentExponent N m k 1 ≤ K) : ∑ b ∈ Finset.range K, ∑ d ∈ Finset.range K,
      (if N (k + d) + d = N k then w 0 b d * leadingMoment 𝓕 r N u m b (k + d) 1 else 0) = 0 := by
  have hV := hE.expansion
  have h1 := h.zero.tendsto_moment_mul hV hN hE.measurable hE.bounded hE.slope_expansion m 0 k 1 hK
  have h2 := (h.zero.tendsto_pole_zero hV hN m hk hkN).const_mul (mol.originCharge : ℂ)
  rw [show momentExponent N m k 0 + 1 = momentExponent N m k 1 by unfold momentExponent; ring] at h2
  have h3 := h1.sub h2
  simp only [mul_zero, sub_zero, zero_add] at h3
  refine (h.isShiftedFamily hE hN).eq_zero_of_tendsto hV hN m hk hkN (h3.congr fun κ => ?_)
  rw [h.moment_source hE, show 2 + 2 * m + k + 1 + N k = momentExponent N m k 1 from rfl]
  ring

end IsDerivativeFamily

end MolecularGround
