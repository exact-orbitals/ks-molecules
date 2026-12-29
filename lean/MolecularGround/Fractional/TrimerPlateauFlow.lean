module

public import MolecularGround.Fractional.TrimerPlateauH1
public import MolecularGround.Fractional.TrimerExchangeRates

/-! The weighted norm estimate along a Coulomb heat evolution. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R E T K : ℝ}

private lemma mass_growth {m : ℝ → ℝ} (hT : 0 ≤ T) (hc : ContinuousOn m (Set.Icc 0 T))
    (h₀ : m 0 ≤ 1) (hd : ∀ t ∈ Set.Ioo 0 T,
      ∃ d, HasDerivAt m d t ∧ d ≤ K * m t) : m T ≤ Real.exp (K*T) := by
  let y := fun t => Real.exp (-(K*t)) * m t
  have hy (t : ℝ) (ht : t ∈ interior (Set.Icc 0 T)) :
      ∃ d, HasDerivAt y d t ∧ d ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨d,h,hbound⟩ := hd t ht
    have he := (((hasDerivAt_id' t).const_mul K).neg.exp).mul h
    simp only [Pi.neg_apply] at he
    exact ⟨_, he, by linarith [mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-(K*t))).le]⟩
  have ha : AntitoneOn y (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (ContinuousOn.mul (by fun_prop) hc)
    · intro t ht
      exact (hy t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      exact (hy t ht).choose_spec.1.deriv.trans_le (hy t ht).choose_spec.2
  have he := ha (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [y, mul_zero, inv_one, Real.exp_zero, one_mul, Real.exp_neg] at he
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp (he.trans h₀) |>.trans_eq (mul_one _)

def weightedWave (g : EquilateralTrimer D) (R : ℝ) (u : Config 3 → ℂ) (x : Config 3) :=
  Real.exp (plateauWeight g R x) • u x

/-- Differential identity for a shifted evolution under the exponential
weight. This records the analytic input before taking the norm estimate. -/
structure WeightedHeatPath (g : EquilateralTrimer D) (E R T : ℝ) where
  u : ℝ → Config 3 → ℂ
  du : ℝ → Fin 3 × Fin 3 → Config 3 → ℂ
  mem : ∀ t ∈ Set.Ioo 0 T, HasH1Gradient (weightedWave g R (u t)) (du t)
  terminal : MemLp (weightedWave g R (u T)) 2 volume
  initial : (∫ x, ‖u 0 x‖ ^ 2) = 1
  source : ∀ x, u 0 x ≠ 0 → ∀ i, dist (pos x i) (g.position i) ≤ R
  continuous : ContinuousOn (fun t => ∫ x, ‖weightedWave g R (u t) x‖ ^ 2) (Set.Icc 0 T)
  derivative : ∀ t ∈ Set.Ioo 0 T, HasDerivAt
    (fun r => ∫ x, ‖weightedWave g R (u r) x‖ ^ 2)
    (2 * ((∫ x, plateauCost g R x * ‖weightedWave g R (u t) x‖ ^ 2) -
      energyForm g.molecule (weightedWave g R (u t)) (du t) +
      E * ∫ x, ‖weightedWave g R (u t) x‖ ^ 2)) t

variable {g : EquilateralTrimer D}

theorem WeightedHeatPath.mass_le (P : WeightedHeatPath g E R T) (hD : 2*R ≤ D)
    (hT : 0 ≤ T)
    (hc : ∀ (f : Config 3 → ℂ) (df : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient f df →
      (∫ x, plateauCost g R x * ‖f x‖ ^ 2) ≤ energyForm g.molecule f df -
        (E-K) * ∫ x, ‖f x‖ ^ 2) :
    (∫ x, ‖weightedWave g R (P.u T) x‖ ^ 2) ≤ Real.exp (2*K*T) := by
  refine mass_growth hT P.continuous ?_ ?_
  · refine le_of_eq (Eq.trans ?_ P.initial)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : P.u 0 x = 0
    · simp [weightedWave,h]
    simp [weightedWave, plateauWeight, fun i => plateau_at_site g hD i i (P.source x h i)]
  · intro t ht
    refine ⟨_, P.derivative t ht, ?_⟩
    linarith [hc _ _ (P.mem t ht)]

private lemma wave_norm_sq {u : Config 3 → ℂ} (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hu.coeFn_toLp hu.coeFn_toLp]
  simp only [real_inner_self_eq_norm_sq]

theorem WeightedHeatPath.entry_le (P : WeightedHeatPath g E R T) (hD : 2*R ≤ D)
    (hm : (∫ x, ‖weightedWave g R (P.u T) x‖ ^ 2) ≤ Real.exp (2*K*T))
    (π : Equiv.Perm (Fin 3)) (hp : ∀ i, π i ≠ i) (v : Config 3 → ℂ)
    (hv : MemLp v 2 volume) (hn : (∫ x, ‖v x‖ ^ 2) = 1)
    (hs : ∀ x, v x ≠ 0 → ∀ i, dist (pos x i) (g.position (π i)) ≤ R) :
    |∫ x, ⟪v x, P.u T x⟫_ℝ| ≤ Real.exp (-3*(D-2*R) + K*T) := by
  have hu := P.terminal
  have he : (∫ x, ⟪v x, P.u T x⟫_ℝ) =
      Real.exp (-3*(D-2*R)) * ⟪hv.toLp v, hu.toLp _⟫_ℝ := by
    rw [inner_eq_integral_of_ae hv.coeFn_toLp hu.coeFn_toLp, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : v x = 0
    · simp [h]
    have hw : plateauWeight g R x = 3*(D-2*R) := by
      simp [plateauWeight, fun i => plateau_at_site g hD i (π i) (hs x h i), hp, mul_sub]
    change ⟪v x, P.u T x⟫_ℝ = Real.exp (-3*(D-2*R)) * ⟪v x, weightedWave g R (P.u T) x⟫_ℝ
    rw [weightedWave, hw, real_inner_smul_right, ← mul_assoc, ← Real.exp_add,
      show -3*(D-2*R) + 3*(D-2*R) = 0 by ring, Real.exp_zero, one_mul]
  have h1 : ‖hv.toLp v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [wave_norm_sq hv, hn, one_pow]
  have h2 : ‖hu.toLp _‖ ≤ Real.exp (K*T) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [wave_norm_sq hu, sq, ← Real.exp_add, show K*T + K*T = 2*K*T by ring]
    exact hm
  rw [he, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (by rw [h1, one_mul]; exact h2)) (Real.exp_pos _).le

/-- The same exponent controls observations at both times M D and 2 M D. -/
theorem eventually_plateau_entry
    (M : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (E T : ℝ),
      (E : EReal) ≤ groundEnergy g.molecule 3 → 0 ≤ T → T ≤ 2*M*D →
      ∀ (P : WeightedHeatPath g E (2*√D) T) (π : Equiv.Perm (Fin 3)),
      (∀ i, π i ≠ i) → ∀ v : Config 3 → ℂ, MemLp v 2 volume → (∫ x, ‖v x‖ ^ 2) = 1 →
      (∀ x, v x ≠ 0 → ∀ i, dist (pos x i) (g.position (π i)) ≤ 2*√D) →
      |∫ x, ⟪v x, P.u T x⟫_ℝ| ≤ Real.exp (-3*D + (12+21*M)*√D) := by
  filter_upwards [eventually_plateau_H1, eventually_ge_atTop (16:ℝ)] with
    D h hD g E T hE hT hT' P π hp v hv hn hs
  have hd : 2 * (2 * √D) ≤ D := by
    nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), sq_nonneg (√D - 4)]
  have hpos : 0 < D := by linarith
  have ht : 21/(2*√D) * T ≤ 21*M*√D := by
    field_simp
    rw [Real.sq_sqrt hpos.le]
    linarith
  exact (P.entry_le hd (P.mass_le hd hT (h g E hE)) π hp v hv hn hs).trans
    (Real.exp_le_exp.mpr (by linarith))


/-- The physical evolution supplies the three-cycle bound in the two-time
test, leaving the compressed block estimates and character identity. -/
theorem eventually_cycleEstimate (M : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (E c C a b A₀ Aₐ Aᵦ T : ℝ),
      (E : EReal) ≤ groundEnergy g.molecule 3 → 12 + 21*M ≤ C → 0 ≤ T → T ≤ 2*M*D →
      ∀ (P : WeightedHeatPath g E (2*√D) T) (π : Equiv.Perm (Fin 3)),
      (∀ i, π i ≠ i) → ∀ v : Config 3 → ℂ, MemLp v 2 volume → (∫ x, ‖v x‖ ^ 2) = 1 →
      (∀ x, v x ≠ 0 → ∀ i, dist (pos x i) (g.position (π i)) ≤ 2*√D) →
      ∀ m₀ mₐ mᵦ : ℝ, 6 * (∫ x, ⟪v x, P.u T x⟫_ℝ) = m₀ + mₐ - 2 * mᵦ →
      |m₀ - A₀| ≤ C * Real.exp (-c * T) →
      |mₐ - Aₐ * Real.exp (-(T*a))| ≤ C * Real.exp (-c * T) →
      |mᵦ - Aᵦ * Real.exp (-(T*b))| ≤ C * Real.exp (-c * T) →
      Nonempty (EquilateralTrimer.CycleEstimate D c C a b A₀ Aₐ Aᵦ T) := by
  filter_upwards [eventually_plateau_entry M] with D h g E c C a b A₀ Aₐ Aᵦ T hE hC hT ht
    P π hp v hv hn hs m₀ mₐ mᵦ hm h₀ hₐ hᵦ
  have he := h g E T hE hT ht P π hp v hv hn hs
  refine ⟨⟨m₀, mₐ, mᵦ, _, hm, he.trans ?_, h₀, hₐ, hᵦ⟩⟩
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg D)))

end MolecularGround.Fractional.Trimer
