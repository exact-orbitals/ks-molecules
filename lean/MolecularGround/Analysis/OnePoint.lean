module

public import MolecularGround.Analysis.SolutionBounds
public import MolecularGround.Analysis.Threshold

/-!
# Densities of one electron

For functions `f j` of the configuration, `onePoint f y` is the sum over `j` of the integrals of
`f j` over the configurations with electron `j` at `y`. It pairs with functions of one position like
the `f j` themselves (`integral_mul_onePoint`). If every `f j` is ball bounded for electron `j`,
then `onePoint f` is bounded, by Lebesgue's differentiation theorem
(`IsBallBounded.exists_onePoint_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

lemma measurePreserving_oneAt : MeasurePreserving oneAt := by
  let e : Fin 3 ≃ Fin 1 × Fin 3 := (Equiv.uniqueProd (Fin 3) (Fin 1)).symm
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).measurePreserving

/-- The configuration with electron `j` at `y` and the others at `z`. -/
def putAt (j : Fin (n + 1)) (y : R3) (z : Config n) : Config (n + 1) :=
  (oneLeaves j).join (oneAt y) z

lemma pos_putAt (j : Fin (n + 1)) (y : R3) (z : Config n) : pos (putAt j y z) j = y := by
  have h := (oneLeaves j).pos_join_inl (oneAt y) z 0
  rw [oneLeaves_inl] at h
  exact h

/-- The integral over the configurations with one electron at `y`, summed over the electrons. -/
def onePoint (f : Fin (n + 1) → Config (n + 1) → ℝ) (y : R3) : ℝ := ∑ j, ∫ z, f j (putAt j y z)

variable {f : Fin (n + 1) → Config (n + 1) → ℝ}

lemma ae_integrable_putAt (hf : ∀ j, Integrable (f j)) :
    ∀ᵐ y, ∀ j, Integrable fun z => f j (putAt j y z) :=
  ae_all_iff.2 fun j => measurePreserving_oneAt.quasiMeasurePreserving.ae
    ((oneLeaves j).integral_join (hf j)).1

private lemma integral_putAt (hf : ∀ j, Integrable (f j)) (j : Fin (n + 1)) :
    (Integrable fun y => ∫ z, f j (putAt j y z)) ∧
      ∫ y, ∫ z, f j (putAt j y z) = ∫ x, f j x := by
  obtain ⟨-, h1, h2⟩ := (oneLeaves j).integral_join (hf j)
  refine ⟨measurePreserving_oneAt.integrable_comp_of_integrable h1, ?_⟩
  rw [← h2, ← measurePreserving_oneAt.map_eq,
    integral_map measurePreserving_oneAt.measurable.aemeasurable
      (by rw [measurePreserving_oneAt.map_eq]; exact h1.aestronglyMeasurable)]
  rfl

lemma integrable_onePoint (hf : ∀ j, Integrable (f j)) : Integrable (onePoint f) :=
  integrable_finsetSum _ fun j _ => (integral_putAt hf j).1

lemma integrable_pos_mul {φ : R3 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C)
    {j : Fin (n + 1)} {b : Config (n + 1) → ℝ} (hb : Integrable b) :
    Integrable fun x => φ (pos x j) * b x :=
  hb.bdd_mul (c := C) (hφ.comp (continuous_pos j).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => hC _)

/-- **Pairing with a function of one position.** -/
lemma integral_mul_onePoint {φ : R3 → ℝ} (h : ∀ j, Integrable fun x => φ (pos x j) * f j x) :
    (Integrable fun y => φ y * onePoint f y) ∧
      ∫ y, φ y * onePoint f y = ∑ j, ∫ x, φ (pos x j) * f j x := by
  have h1 := integral_putAt h
  simp only [pos_putAt, integral_const_mul] at h1
  simp only [onePoint, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun j _ => (h1 j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ => (h1 j).1]
  exact Finset.sum_congr rfl fun j _ => (h1 j).2

/-- **Bounded densities.** -/
theorem IsBallBounded.exists_onePoint_le (hf : ∀ j, IsBallBounded j (f j)) :
    ∃ C, ∀ᵐ y, |onePoint f y| ≤ C := by
  choose B hB using fun j => (hf j).bound
  have h0 := fun j => (hf j).integrable
  set M : R3 → ℝ := onePoint fun j x => |f j x|
  have hM : Integrable M := integrable_onePoint fun j => (h0 j).abs
  set v := (volume (Metric.ball (0 : R3) 1)).toReal
  have hv : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have h1 : ∀ y r, 0 < r → ⨍ x in Metric.closedBall y r, M x ≤ 8 * (∑ j, B j) / v := by
    intro y r hr
    have hφ : ∀ j, Integrable fun x =>
        (Metric.closedBall y r).indicator (fun _ => (1 : ℝ)) (pos x j) * |f j x| := fun j =>
      integrable_pos_mul (C := 1) (measurable_const.indicator measurableSet_closedBall) (fun x => by
        by_cases hx : x ∈ Metric.closedBall y r <;> simp [hx]) (h0 j).abs
    have h2 : ∫ x in Metric.closedBall y r, M x ≤ (∑ j, B j) * (2 * r) ^ 3 := by
      rw [← integral_indicator measurableSet_closedBall]
      have e1 : (Metric.closedBall y r).indicator M =
          fun x => (Metric.closedBall y r).indicator (fun _ => (1 : ℝ)) x * M x := by
        funext x
        by_cases hx : x ∈ Metric.closedBall y r <;> simp [hx]
      rw [e1, (integral_mul_onePoint hφ).2, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => le_trans ?_ (hB j y (2 * r) (by positivity))
      have hms : MeasurableSet {x : Config (n + 1) | ‖pos x j - y‖ < 2 * r} :=
        measurableSet_lt ((continuous_pos j).sub continuous_const).norm.measurable measurable_const
      rw [← integral_indicator hms]
      refine integral_mono (hφ j) ((h0 j).abs.indicator hms) fun x => ?_
      by_cases hx : pos x j ∈ Metric.closedBall y r
      · have h4 : x ∈ {x : Config (n + 1) | ‖pos x j - y‖ < 2 * r} := by
          have := mem_closedBall_iff_norm.1 hx
          change _ < _
          linarith
        simp [hx, Set.indicator_of_mem h4]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have h5 : volume.real (Metric.closedBall y r) = r ^ 3 * v := by
      rw [Measure.real, Measure.addHaar_closedBall _ _ hr.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [v]
    rw [setAverage_eq, h5, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
    refine h2.trans_eq ?_
    field_simp
    ring
  refine ⟨8 * (∑ j, B j) / v, ?_⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hM.locallyIntegrable 1,
    ae_integrable_putAt h0] with y hy hy'
  have h6 := hy (l := atTop) (fun _ : ℕ => y) (fun k : ℕ => 1 / ((k : ℝ) + 1))
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k => by simp only [Set.mem_Ioi]; positivity⟩)
    (.of_forall fun k => Metric.mem_closedBall_self (by positivity))
  have h7 : M y ≤ 8 * (∑ j, B j) / v :=
    le_of_tendsto h6 (.of_forall fun k => h1 y _ (by positivity))
  refine le_trans ?_ h7
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs)

end MolecularGround
