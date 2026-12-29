module

public import MolecularGround.Fractional.TrimerPenalizedShift
public import MolecularGround.Analysis.SecondDerivative
public import MolecularGround.Fractional.TrimerLowSectorUpper

/-! The exterior-gradient cost for three labelled electrons. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R : ℝ}

private lemma half_far (g : EquilateralTrimer D) (hp : 0 < R)
    {x : R3} (hx : ∀ i, R/2 < dist x (g.position i)) :
    0 ≤ penalizedPotential g R (1/2) x + (1/2 + 6/R) := by
  have hle : (∑ j, 1 / dist x (g.position j)) ≤ ∑ _j : Fin 3, 2 / R := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact (one_div_le_one_div_of_le (by positivity) (hx j).le).trans_eq (by ring)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  push_cast at hle
  have hind : (exterior g R).indicator (fun _ => (1/2:ℝ)) x ≤ 1/2 := by
    rw [Set.indicator]
    split <;> [exact le_rfl; positivity]
  change 0 ≤ -(∑ j, 1 / dist x (g.position j)) -
    (exterior g R).indicator (fun _ => 1/2) x + (1/2 + 6/R)
  linarith [show 3*(2/R) = 6/R by ring]

/-- The loss of half a unit per exterior electron is admissible. -/
theorem eventually_half_shift :
    ∀ᶠ R : ℝ in atTop, ∀ D, 2*R ≤ D → ∀ g : EquilateralTrimer D,
      ValidFormShift ℂ (penalizedPotential g R (1/2)) (1/2+7/R) := by
  obtain ⟨C,hC,hcut⟩ := exists_angles
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*C)] with R hR hRC D hD g
  have hv := penalized_locallyIntegrable g R (1/2)
  have hd : 0 < D := by linarith
  have h₄ : 4 / D ≤ 6 / R := by field_simp; linarith
  apply complex_shift hv
  intro f hf
  rw [← density_integral hv hf]
  refine le_trans ?_ (density_mono hv hf (s := 1/2 + 6/R +
      ((Finset.univ : Finset (Fin 3)).card : ℝ) * (R⁻¹ ^ 2 * C/2)) (by
    rw [Finset.card_univ, Fintype.card_fin]; push_cast; field_simp; linarith))
  refine localize_sites hv (by positivity) (fun i => hcut R hR (g.position i))
    ?_ ?_ Finset.univ hf (by simp)
  · intro i u hu hz
    refine (atomic_lower (g.position i) u hu).trans (integral_mono
      (density_integrable (atomic_locallyIntegrable _) hu _) (density_integrable hv hu _) ?_)
    intro x
    by_cases hx : R ≤ dist x (g.position i)
    · simp [localDensity,hz x hx]
    have hc := near_nucleus g hR hD i (lt_of_not_ge hx)
    have h : x ∉ exterior g R := fun h => hx (h i)
    have he : penalizedPotential g R (1/(2*R)) x = penalizedPotential g R (1/2) x := by
      simp [penalizedPotential, h]
    rw [he] at hc
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · intro u _ hz
    apply integral_nonneg
    intro x
    apply add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    by_cases hx : ∃ i, dist x (g.position i) ≤ R/2
    · obtain ⟨i,hi⟩ := hx
      simp [hz i x hi]
    push Not at hx
    exact mul_nonneg (half_far g hR hx) (sq_nonneg _)

def plateau (g : EquilateralTrimer D) (R : ℝ) (i : Fin 3) (y : R3) :=
  min (max (dist y (g.position i) - R) 0) (D-2*R)

theorem plateau_lipschitz (g : EquilateralTrimer D) (i : Fin 3) :
    LipschitzWith 1 (plateau g R i) := by
  have h : LipschitzWith 1 (fun y => dist y (g.position i) - R) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [dist_sub_right, Real.dist_eq] using abs_dist_sub_le x y (g.position i)
  exact (h.max_const 0).min_const _

theorem plateau_at_site (g : EquilateralTrimer D) (hD : 2*R ≤ D) (i j : Fin 3)
    {y : R3} (h : dist y (g.position j) ≤ R) :
    plateau g R i y = if j = i then 0 else D-2*R := by
  unfold plateau
  split
  · subst j
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  · rename_i hne
    have ht := dist_triangle_left (g.position j) (g.position i) y
    rw [g.equilateral j i hne] at ht
    exact min_eq_right ((by linarith : D-2*R ≤ dist y (g.position i) - R).trans (le_max_left _ _))

theorem plateau_gradient (g : EquilateralTrimer D) (hD : 2*R ≤ D) (i : Fin 3) (y : R3) :
    1/2 * (∑ a, (partialDeriv a (plateau g R i) y)^2) ≤
      (exterior g R).indicator (fun _ => 1/2) y := by
  by_cases h : y ∈ exterior g R
  · rw [Set.indicator_of_mem h, sum_partialDeriv_sq, gradient, LinearIsometryEquiv.norm_map]
    have hc : ‖fderiv ℝ (plateau g R i) y‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (plateau_lipschitz (R := R) g i) (x₀ := y)
    nlinarith [norm_nonneg (fderiv ℝ (plateau g R i) y)]
  · rw [Set.indicator_of_notMem h]
    change ¬ ∀ j, R ≤ dist y (g.position j) at h
    obtain ⟨j,hj⟩ := not_forall.mp h
    have he : plateau g R i =ᶠ[𝓝 y] (fun _ => if j = i then 0 else D-2*R) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball (g.position j) R from
        lt_of_not_ge hj)] with x hx
      exact plateau_at_site g hD i j (Metric.mem_ball.mp hx).le
    simp [partialDeriv, he.fderiv_eq]

/-- The test-weight increase on any cyclic assignment between the inner
balls. Each of the three electrons is transported to a different site. -/
theorem plateau_increase (g : EquilateralTrimer D) (hD : 2*R ≤ D)
    (π : Equiv.Perm (Fin 3)) (hp : ∀ i, π i ≠ i)
    (x y : Config 3) (hx : ∀ i, dist (pos x i) (g.position i) ≤ R)
    (hy : ∀ i, dist (pos y i) (g.position (π i)) ≤ R) :
    (∑ i, plateau g R i (pos y i)) - (∑ i, plateau g R i (pos x i)) = 3*(D-2*R) := by
  simp [fun i => plateau_at_site g hD i i (hx i),
    fun i => plateau_at_site g hD i (π i) (hy i), hp, mul_sub]

private lemma slot_positive {v : R3 → ℝ} {s : ℝ}
    (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℂ v s)
    {f : Config 3 → ℂ} (hf : IsTest f) (j : Fin 3) :
    Integrable (sectorSlotDensity v s f j) ∧ 0 ≤ ∫ x, sectorSlotDensity v s f j x := by
  have hp : Integrable (fun x => (v (pos x j) + s) * ‖f x‖ ^ 2) :=
    integrable_sectorSlotPotential (hv.add (locallyIntegrable_const s)) hf j
  have hk : Integrable (fun x => 1/2 * ∑ a, ‖partialDeriv (j,a) f x‖ ^ 2) :=
    (integrable_finsetSum _ fun a _ =>
      (hf.partialDeriv (j,a)).memLp.integrable_norm_pow two_ne_zero).const_mul _
  refine ⟨hk.add hp, ?_⟩
  rw [integral_sectorSlotDensity_eq_shiftedForms hf j hp]
  exact integral_nonneg fun z => hs _ (isTest_sectorSlotSlice hf j z)


/-- The squared gradient cost is measured per electron, irrespective of
whether its nearest site is also occupied by another electron. -/
def plateauLoss (g : EquilateralTrimer D) (R : ℝ) (x : Config 3) :=
  ∑ j, 1/2 * ∑ a, (partialDeriv a (plateau g R j) (pos x j))^2

private lemma density_loss (g : EquilateralTrimer D) (hD : 2*R ≤ D)
    (f : Config 3 → ℂ) (x : Config 3) (s : ℝ) :
    plateauLoss g R x * ‖f x‖ ^ 2 ≤
      (1/2 * ∑ q, ‖partialDeriv q f x‖ ^ 2 + g.molecule.coulombEnergy x * ‖f x‖ ^ 2) +
      (3*s) * ‖f x‖ ^ 2 -
      ∑ j, sectorSlotDensity (penalizedPotential g R (1/2)) s f j x := by
  have hp := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => plateau_gradient g hD j (pos x j))
  have hn : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, if j < k then 1 / dist (pos x j) (pos x k) else 0 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by split <;> positivity
  have he := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖f x‖)
  have hr := mul_nonneg hn (sq_nonneg ‖f x‖)
  unfold plateauLoss sectorSlotDensity penalizedPotential Molecule.coulombEnergy
  rw [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [← Finset.mul_sum] at he ⊢
  linarith

/-- Scalar three-body Coulomb form estimate, before imposing statistics. -/
theorem eventually_plateau_form :
    ∀ᶠ R : ℝ in atTop, ∀ D, 2*R ≤ D → ∀ (g : EquilateralTrimer D) (f : Config 3 → ℂ),
      IsTest f → (∫ x, plateauLoss g R x * ‖f x‖ ^ 2) ≤
        energyForm g.molecule f (fun q => partialDeriv q f) +
          (3/2 + 21/R) * ∫ x, ‖f x‖ ^ 2 := by
  filter_upwards [eventually_half_shift] with R hs D hD g f hf
  let s := 1/2 + 7/R
  let v := penalizedPotential g R (1/2)
  have hj := slot_positive (penalized_locallyIntegrable _ _ _) (hs D hD g) hf
  have hi : Integrable (fun x => ∑ j, sectorSlotDensity v s f j x) :=
    integrable_finsetSum _ fun j _ => (hj j).1
  have hn : 0 ≤ ∫ x, ∑ j, sectorSlotDensity v s f j x := by
    rw [integral_finsetSum _ fun j _ => (hj j).1]
    exact Finset.sum_nonneg fun j _ => (hj j).2
  have h := hf.hasH1Gradient
  have he : Integrable (fun x => 1/2 * ∑ q, ‖partialDeriv q f x‖ ^ 2 +
      g.molecule.coulombEnergy x * ‖f x‖ ^ 2) :=
    h.integrable_kinetic.add (h.integrable_coulomb _)
  have hm := h.integrable_sq.const_mul (3*s)
  rw [show 3/2 + 21/R = 3*s by unfold s; ring, energyForm, ← integral_const_mul,
    ← integral_add he hm]
  refine le_trans ?_ (sub_le_self _ hn)
  refine le_trans ?_ (integral_sub (show Integrable (fun x : Config 3 => (1/2 * ∑ q, ‖partialDeriv q f x‖ ^ 2 +
    g.molecule.coulombEnergy x * ‖f x‖ ^ 2) + 3*s * ‖f x‖ ^ 2) from he.add hm) hi).le
  exact integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    ((he.add hm).sub hi) (ae_of_all _ fun x => density_loss g hD f x s)


def plateauWeight (g : EquilateralTrimer D) (R : ℝ) (x : Config 3) :=
  ∑ j, plateau g R j (pos x j)

private def injectL (j : Fin 3) : R3 →L[ℝ] Config 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun q => if q.1 = j then y q.2 else 0
      map_add' := fun _ _ => by ext q; by_cases h : q.1 = j <;> simp [h]
      map_smul' := fun _ _ => by ext q; by_cases h : q.1 = j <;> simp [h] }

private lemma injectL_single (j a : Fin 3) :
    injectL j (EuclideanSpace.single a 1) = EuclideanSpace.single (j,a) 1 := by
  ext ⟨k,b⟩
  change (if k = j then EuclideanSpace.single a (1:ℝ) b else 0) =
    EuclideanSpace.single (j,a) (1:ℝ) (k,b)
  by_cases h : k = j <;> simp [h]

private lemma plateau_slice (g : EquilateralTrimer D) (x : Config 3) (j : Fin 3) (y : R3) :
    plateauWeight g R (x + injectL j (y - pos x j)) =
      plateau g R j y + ∑ k ∈ Finset.univ.erase j, plateau g R k (pos x k) := by
  unfold plateauWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hs : pos (x + injectL j (y - pos x j)) j = y := by
    ext a
    change x (j,a) + (if j = j then (y - pos x j) a else 0) = _
    simp [pos]
  rw [hs]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => congrArg _ ?_)
  ext a
  change x (k,a) + (if k = j then (y - pos x j) a else 0) = _
  simp [pos,(Finset.mem_erase.mp hk).1]

theorem plateauWeight_gradient (g : EquilateralTrimer D) (x : Config 3) :
    1/2 * ‖∇ (plateauWeight g R) x‖ ^ 2 ≤ plateauLoss g R x := by
  by_cases h : DifferentiableAt ℝ (plateauWeight g R) x
  · have he (j a : Fin 3) : partialDeriv (j,a) (plateauWeight g R) x =
        partialDeriv a (plateau g R j) (pos x j) := by
      let y := pos x j
      have h₁ : HasFDerivAt (fun z => x + injectL j (z - y)) (injectL j) y := by
        simpa using (((injectL j).hasFDerivAt.comp y
          ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const y)).const_add x)
      have h₂ := (show DifferentiableAt ℝ (plateauWeight g R) (x + injectL j (y-y)) by
        simpa using h).hasFDerivAt.comp y h₁
      simp only [Function.comp_def, y, plateau_slice, sub_self, map_zero, add_zero] at h₂
      have h₃ := h₂.fderiv
      rw [fderiv_add_const] at h₃
      rw [partialDeriv, partialDeriv, h₃, ContinuousLinearMap.comp_apply, injectL_single]
    rw [← sum_partialDeriv_sq, Fintype.sum_prod_type, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by simp only [he])
  · rw [gradient, fderiv_zero_of_not_differentiableAt h, map_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem plateauLoss_integrable (g : EquilateralTrimer D) (hD : 2*R ≤ D)
    {f : Config 3 → ℂ} (hf : IsTest f) :
    Integrable (fun x => plateauLoss g R x * ‖f x‖ ^ 2) := by
  have hm : Measurable (plateauLoss g R) := by
    unfold plateauLoss
    refine Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_
    refine Finset.measurable_fun_sum _ fun a _ => Measurable.pow_const ?_ _
    exact (measurable_fderiv_apply_const ℝ (plateau g R j)
      (EuclideanSpace.single a 1)).comp (continuous_pos j).measurable
  refine (hf.hasH1Gradient.integrable_sq.const_mul (3/2:ℝ)).mono_nonneg
    (hm.mul (hf.smooth.continuous.measurable.norm.pow_const _)).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)) ?_
  refine ae_of_all _ fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ ∑ _ : Fin 3, (1/2:ℝ) := by
      refine Finset.sum_le_sum fun j _ => (plateau_gradient g hD j (pos x j)).trans ?_
      rw [Set.indicator]; split <;> norm_num
    _ = _ := by norm_num

/-- The conjugation form bound with L = √D and plateaus of radius 2L.
The energy may be any scalar level below the fermionic ground. -/
theorem eventually_plateau_conjugation :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (E : ℝ),
      (E : EReal) ≤ groundEnergy g.molecule 3 → ∀ (f : Config 3 → ℂ), IsTest f →
      (∫ x, 1/2 * ‖∇ (plateauWeight g (2 * √D)) x‖ ^ 2 * ‖f x‖ ^ 2) ≤
        energyForm g.molecule f (fun q => partialDeriv q f) -
          (E - 21/(2 * √D)) * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨D₀, _, hu⟩ := low_sector_upper (ε := 3) (by norm_num)
  have ht : Tendsto (fun D : ℝ => 2 * √D) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually eventually_plateau_form, eventually_ge_atTop D₀,
    eventually_ge_atTop (16:ℝ)] with D h hD h₁ g E hE f hf
  have hd : 2 * (2 * √D) ≤ D := by
    nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), sq_nonneg (√D - 4)]
  have he : E ≤ -3/2 := by
    have h₂ := EReal.coe_le_coe_iff.mp (hE.trans (hu D hD g).2)
    linarith
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => by
    change 0 ≤ 1/2 * ‖∇ (plateauWeight g (2 * √D)) x‖ ^ 2 * ‖f x‖ ^ 2
    positivity) (plateauLoss_integrable g hd hf) (ae_of_all _ fun x =>
      mul_le_mul_of_nonneg_right (plateauWeight_gradient g x) (sq_nonneg _))) ?_
  refine (h D hd g f hf).trans ?_
  rw [sub_eq_add_neg, ← neg_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith)
    (integral_nonneg fun x => sq_nonneg _))

end MolecularGround.Fractional.Trimer
