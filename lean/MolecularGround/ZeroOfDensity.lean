module

public import MolecularGround.Eigenvectors
public import MolecularGround.Analysis.Coulomb

/-!
# A zero of the density is a zero of every state in it

If a continuous density vanishes at `p`, then every state that enters it with positive weight
vanishes at `p`.
-/

open MeasureTheory Filter Topology

public section

namespace MolecularGround

lemma State.integrable_sq {mol : Molecule} {n : ℕ} (s : State mol n) (σ : Spins n) :
    Integrable fun x => ‖s.ψ σ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (s.hasH1Gradient σ).memLp.aestronglyMeasurable).1
    (s.hasH1Gradient σ).memLp

lemma State.integrable_electronsIn {mol : Molecule} {n : ℕ} (s : State mol n) {A : Set R3}
    (hA : MeasurableSet A) (σ : Spins n) (j : Fin n) :
    Integrable fun x => A.indicator (fun _ => (1 : ℝ)) (pos x j) * ‖s.ψ σ x‖ ^ 2 := by
  refine (s.integrable_sq σ).bdd_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
  · exact ((measurable_const.indicator hA).comp (continuous_pos j).measurable).aestronglyMeasurable
  · by_cases h : pos x j ∈ A <;> simp [h]

lemma State.electronsIn_nonneg {mol : Molecule} {n : ℕ} (s : State mol n) (A : Set R3) :
    0 ≤ s.electronsIn A :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg
    (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)

/-- The probability that electron `j` is in `A`, with the spins `σ`, is at most the expected number
of electrons there. -/
lemma State.setIntegral_le_electronsIn {mol : Molecule} {n : ℕ} (s : State mol n) {A : Set R3}
    (hA : MeasurableSet A) (σ : Spins n) (j : Fin n) :
    ∫ x in {x | pos x j ∈ A}, ‖s.ψ σ x‖ ^ 2 ≤ s.electronsIn A := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun σ => ∫ x,
    (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖s.ψ σ x‖ ^ 2)
    (fun _ _ => integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)) (Finset.mem_univ σ))
  have hm : MeasurableSet {x : Config n | pos x j ∈ A} := (continuous_pos j).measurable hA
  rw [← integral_indicator hm]
  refine integral_mono ((s.integrable_sq σ).indicator hm) ?_
    fun x => ?_
  · simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => s.integrable_electronsIn hA σ i
  · have h : A.indicator (fun _ => (1 : ℝ)) (pos x j) ≤
        ∑ i, A.indicator (fun _ => (1 : ℝ)) (pos x i) :=
      Finset.single_le_sum (f := fun i => A.indicator (fun _ => (1 : ℝ)) (pos x i))
        (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ j)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    by_cases hx : pos x j ∈ A
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]

/-- If the integral of `ρ` over every region is the expected number of electrons there, and `ρ` is
continuous with `ρ p = 0`, then every state of positive weight vanishes at `p`. -/
theorem vanishesAt_of_density_eq_zero {mol : Molecule} {n : ℕ} {w : ℕ → ℝ} {s : ℕ → State mol n}
    {ρ : R3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hρ : ∀ A, MeasurableSet A → HasSum (fun k => w k * (s k).electronsIn A) (∫ x in A, ρ x))
    (hc : Continuous ρ) {p : R3} (hp : ρ p = 0) {k : ℕ} (hk : 0 < w k) :
    VanishesAt p (s k).ψ := by
  intro σ j
  set c := (volume (Metric.ball (0 : R3) 1)).toReal
  have hvol : ∀ r : ℝ, 0 ≤ r → (volume (Metric.ball p r)).toReal = r ^ 3 * c := fun r hr => by
    rw [Measure.addHaar_ball volume p hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr _), finrank_euclideanSpace_fin]
  rw [VanishesWhen, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : 0 < ε * w k / (c + 1) := by positivity
  obtain ⟨δ, hδ, hδρ⟩ := Metric.continuous_iff.1 hc p _ hε'
  refine ⟨δ, hδ, fun {r} hr hrδ => ?_⟩
  have hr0 : 0 < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrδ
  have h1 := (s k).setIntegral_le_electronsIn
    (Metric.isOpen_ball (x := p) (ε := r)).measurableSet σ j
  have h2 := le_hasSum (hρ _ (Metric.isOpen_ball (x := p) (ε := r)).measurableSet) k
    fun i _ => mul_nonneg (hw i) ((s i).electronsIn_nonneg _)
  have h3 : ∫ x in Metric.ball p r, ρ x ≤ ε * w k / (c + 1) * (r ^ 3 * c) := by
    rw [← hvol r hr0.le]
    have hfin : volume (Metric.ball p r) < ⊤ := measure_ball_lt_top
    refine (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (f := ρ) hfin fun x hx => ?_)
    have := hδρ x ((Metric.mem_ball.1 hx).trans hrδ)
    rw [hp, Real.dist_eq, sub_zero] at this
    exact this.le
  have hnonneg : 0 ≤ ∫ x in {x | dist (pos x j) p < r}, ‖(s k).ψ σ x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnonneg (pow_nonneg hr0.le _)),
    div_lt_iff₀ (pow_pos hr0 _)]
  refine lt_of_le_of_lt h1 ?_
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have h4 : w k * (s k).electronsIn (Metric.ball p r) < w k * (ε * r ^ 3) := by
    refine lt_of_le_of_lt (h2.trans h3) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : 0 < ε * w k * r ^ 3 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_left h4 hk.le

end MolecularGround
