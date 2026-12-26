module

public import MolecularGround.Analysis.MassNearSet
public import MolecularGround.Analysis.SixPoints
public import MolecularGround.Analysis.StateShift
public import MolecularGround.Analysis.UnitField
public import MolecularGround.Analysis.MinimizerEquation

/-!
# No zero at the only nucleus

Let all nuclei be at the point `p`, and let `s` be a state of least energy that vanishes when an
electron is at `p`. Then `s = 0`.

1. A shift of all electrons by `a` changes only the attraction. By the mean value property of
   `1/|y|` the energy grows by `o(|a|²)` (`tendsto_excess_shift`).
2. By the inequality of Cauchy and Schwarz the first derivative of the attraction is orthogonal to
   the density `∑_σ |ψ_σ|²`, against symmetric functions (`integral_force_eq_zero`). So the sum of
   the forces of the nucleus on all electrons is zero wherever the density is not.
3. This sum is almost nowhere zero.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

namespace State

variable {mol : Molecule} {n : ℕ} (s : State mol n) {E : ℝ} {p : R3}

lemma sum_attractionChange_eq (a : R3) (m : Config n → ℝ) (x : Config n) :
    ∑ σ, attractionChange mol a x * ⟪s.ψ σ x, m x • s.ψ σ x⟫_ℝ =
      attractionChange mol a x * m x * s.totalDensity x := by
  simp only [totalDensity, real_inner_smul_right, real_inner_self_eq_norm_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

lemma integrable_attractionChange_mul (a : R3) :
    Integrable fun x => attractionChange mol a x * s.totalDensity x := by
  refine (integrable_finsetSum Finset.univ fun σ _ =>
    s.integrable_attractionChange s a σ).congr (ae_of_all _ fun x => ?_)
  simpa using s.sum_attractionChange_eq a (fun _ => 1) x

/-- The energy of the shifted state. -/
lemma excess_shift (hs : s.excess E = 0) (a : R3) :
    (s.shift a).excess E = ∫ x, attractionChange mol a x * s.totalDensity x := by
  rw [excess_eq_pairing, pairing_shift, ← excess_eq_pairing, hs, zero_add,
    ← integral_finsetSum _ fun σ _ => s.integrable_attractionChange s a σ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simpa using s.sum_attractionChange_eq a (fun _ => 1) x

/-- The product with a bounded function is still orthogonal to the state after the shift, up to the
change of the attraction. -/
lemma sq_integral_attractionChange_le (hE : (E : EReal) ≤ groundEnergy mol n)
    (hs : s.excess E = 0) {m : Config n → ℝ} (hm : IsBoundedSmooth m)
    (hsymm : ∀ (π : Equiv.Perm (Fin n)) x, m (permute π x) = m x) : ∃ C, ∀ a,
      (∫ x, attractionChange mol a x * m x * s.totalDensity x) ^ 2 ≤ C * (s.shift a).excess E := by
  let t := s.mul hm hsymm
  obtain ⟨C, hC, h⟩ := exists_excess_le mol n E
  refine ⟨C * (t.gradSq + t.normSq), fun a => ?_⟩
  have h1 := (s.shift a).pairing_sq_le (t.shift a) hE
  rw [pairing_shift, s.pairing_eq_zero hE hs, zero_add,
    ← integral_finsetSum _ fun σ _ => s.integrable_attractionChange t a σ] at h1
  have h2 := h (t.shift a)
  rw [gradSq_shift, normSq_shift] at h2
  have h3 : ∫ x, attractionChange mol a x * m x * s.totalDensity x =
      ∫ x, ∑ σ, attractionChange mol a x * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ :=
    integral_congr_ae (ae_of_all _ fun x => (s.sum_attractionChange_eq a m x).symm)
  rw [h3]
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 ((s.shift a).excess_nonneg hE)

end State

variable {mol : Molecule} {n : ℕ} {p : R3}

lemma potential_of_atom (hp : ∀ a, mol.position a = p) (y : R3) :
    mol.potential y = mol.totalCharge * (1 / ‖y - p‖) := by
  simp only [Molecule.potential, Molecule.totalCharge, hp, dist_eq_norm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma attractionChange_of_atom (hp : ∀ a, mol.position a = p) (a : R3) (x : Config n) :
    attractionChange mol a x = mol.totalCharge *
      ∑ j, (1 / ‖pos x j - p‖ - 1 / ‖pos x j - p - a‖) := by
  rw [attractionChange, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [potential_of_atom hp, potential_of_atom hp, sub_right_comm, mul_sub]

lemma totalCharge_nonneg : 0 ≤ mol.totalCharge :=
  Finset.sum_nonneg fun a _ => (mol.charge_pos a).le

lemma ae_pos_ne (p : R3) : ∀ᵐ x : Config n, ∀ j, pos x j - p ≠ 0 :=
  ae_all_iff.2 fun j => ((isRelative_posL j).ae_ne p).mono fun _ hx => hx

namespace State

variable (s : State mol n) {E : ℝ}

/-- **A shift costs little energy.** If a state of least energy vanishes when an electron is at the
only nucleus, then a shift by a small vector `a` raises the energy by `o(|a|²)`. -/
theorem tendsto_excess_shift (hE : (E : EReal) ≤ groundEnergy mol n) (hs : s.excess E = 0)
    (hp : ∀ a, mol.position a = p) (h : VanishesAt p s.ψ) (i : Fin 3) :
    Tendsto (fun r => (s.shift (EuclideanSpace.single i r)).excess E / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let k : ℝ → Fin n → Config n → ℝ := fun r j x =>
    r ^ 2 / (‖pos x j - p‖ * (‖pos x j - p‖ ^ 2 + r ^ 2) ^ 2) * s.totalDensity x
  have hk : ∀ j, (∀ᶠ r in 𝓝[>] 0, Integrable (k r j)) ∧
      Tendsto (fun r => ∫ x, k r j x) (𝓝[>] 0) (𝓝 0) := fun j =>
    tendsto_integral_kernel_mul s.integrable_totalDensity s.totalDensity_nonneg
    ((continuous_pos j).measurable.sub_const p).norm
    ((ae_pos_ne (n := n) p).mono fun x hx => norm_pos_iff.2 (hx j)) (s.tendsto_totalDensity h j)
  have h1 : Tendsto (fun r => mol.totalCharge * 150 * ∑ j, ∫ x, k r j x) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun j _ => (hk j).2).const_mul (mol.totalCharge * 150)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun r => div_nonneg ((s.shift _).excess_nonneg hE) (sq_nonneg r)) ?_
  filter_upwards [eventually_all.2 fun j => (hk j).1, self_mem_nhdsWithin] with r hi hr
  have hr0 : 0 < r := hr
  let e : R3 → ℝ := fun a => (s.shift a).excess E
  have h2 : ∀ a, 0 ≤ e a := fun a => (s.shift a).excess_nonneg hE
  have h3 : e (EuclideanSpace.single i r) ≤
      ∑ i, (e (EuclideanSpace.single i r) + e (EuclideanSpace.single i (-r))) :=
    (le_add_of_nonneg_right (h2 _)).trans (Finset.single_le_sum
      (f := fun i => e (EuclideanSpace.single i r) + e (EuclideanSpace.single i (-r)))
      (fun i _ => add_nonneg (h2 _) (h2 _)) (Finset.mem_univ i))
  have i1 := s.integrable_attractionChange_mul
  have i2 : ∀ i, Integrable fun x => attractionChange mol (EuclideanSpace.single i r) x *
      s.totalDensity x + attractionChange mol (EuclideanSpace.single i (-r)) x *
        s.totalDensity x := fun i => (i1 _).add (i1 _)
  have h4 : ∑ i, (e (EuclideanSpace.single i r) + e (EuclideanSpace.single i (-r))) =
      ∫ x, ∑ i, (attractionChange mol (EuclideanSpace.single i r) x * s.totalDensity x +
        attractionChange mol (EuclideanSpace.single i (-r)) x * s.totalDensity x) := by
    rw [integral_finsetSum _ fun i _ => i2 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (i1 _) (i1 _)]
    simp only [e, s.excess_shift hs]
  have h5 : ∫ x, ∑ i, (attractionChange mol (EuclideanSpace.single i r) x * s.totalDensity x +
        attractionChange mol (EuclideanSpace.single i (-r)) x * s.totalDensity x) ≤
      ∫ x, r ^ 2 * (mol.totalCharge * 150 * ∑ j, k r j x) := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => i2 i)
      (((integrable_finsetSum _ fun j _ => hi j).const_mul _).const_mul _) ?_
    filter_upwards [ae_pos_ne p] with x hx
    have h6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => sum_six_points_le (hx j) hr0
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6
      (totalCharge_nonneg (mol := mol))) (s.totalDensity_nonneg x)
    refine Eq.trans_le ?_ (h7.trans_eq ?_)
    · simp only [attractionChange_of_atom hp]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · simp only [k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hi j] at h5
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h3.trans (h4.trans_le h5)

/-- The force in the direction `i` is orthogonal to the density, against symmetric functions. -/
theorem integral_force_eq_zero (hE : (E : EReal) ≤ groundEnergy mol n) (hs : s.excess E = 0)
    (h0 : 0 < mol.numNuclei) (hp : ∀ a, mol.position a = p) (h : VanishesAt p s.ψ) (i : Fin 3)
    {m : Config n → ℝ} (hm : IsBoundedSmooth m)
    (hsymm : ∀ (π : Equiv.Perm (Fin n)) x, m (permute π x) = m x) {δ : ℝ} (hδ : 0 < δ)
    (hmδ : ∀ x, m x ≠ 0 → ∀ j, 2 * δ ≤ ‖pos x j - p‖) :
    (Integrable fun x => m x * (∑ j, unitField (pos x j - p) i) * s.totalDensity x) ∧
      ∫ x, m x * (∑ j, unitField (pos x j - p) i) * s.totalDensity x = 0 := by
  set Z := mol.totalCharge with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun a _ => mol.charge_pos a) ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  obtain ⟨M, hM⟩ := hm.bounded
  have hMn := fun x => (abs_nonneg _).trans (hM x)
  refine ⟨s.integrable_totalDensity.bdd_mul (c := M * (n * ((2 * δ)⁻¹ ^ 2))) ?_
    (ae_of_all _ fun x => ?_), ?_⟩
  · exact (hm.smooth.continuous.measurable.mul (Finset.measurable_sum _ fun j _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_unitField.comp
        ((continuous_pos j).measurable.sub_const p)))).aestronglyMeasurable
  · rcases eq_or_ne (m x) 0 with h2 | h2
    · rw [h2, zero_mul, norm_zero]
      have := hMn x
      positivity
    · rw [norm_mul]
      refine mul_le_mul (hM x) ?_ (norm_nonneg _) (hMn x)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      refine (PiLp.norm_apply_le _ i).trans ?_
      rw [norm_unitField]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (hmδ x h2 j)) 2
  let a : ℝ → R3 := fun r => EuclideanSpace.single i r
  let F : ℝ → Config n → ℝ := fun r x =>
    r⁻¹ * (attractionChange mol (a r) x * m x * s.totalDensity x)
  have ha : ∀ r, 0 < r → ‖a r‖ = r := fun r hr => by
    simp only [a, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]
  -- the limit by dominated convergence
  have h1 : Tendsto (fun r => ∫ x, F r x) (𝓝[>] 0)
      (𝓝 (∫ x, -Z * (m x * (∑ j, unitField (pos x j - p) i) * s.totalDensity x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Z * (n * (2 * δ ^ 2)⁻¹) * M * s.totalDensity x) ?_ ?_
      (s.integrable_totalDensity.const_mul _) ?_
    · refine Eventually.of_forall fun r => ?_
      refine AEStronglyMeasurable.const_mul ?_ _
      refine ((s.integrable_attractionChange_mul (a r)).aestronglyMeasurable.mul
        hm.smooth.continuous.aestronglyMeasurable).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]
      ring
    · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      refine ae_of_all _ fun x => ?_
      have hd := s.totalDensity_nonneg x
      have hM0 := hMn x
      rcases eq_or_ne (m x) 0 with h2 | h2
      · simp only [F, h2, mul_zero, zero_mul, norm_zero]
        positivity
      · have h3 : |∑ j, (1 / ‖pos x j - p‖ - 1 / ‖pos x j - p - a r‖)| ≤
            n * (r * (2 * δ ^ 2)⁻¹) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
            fun j _ => abs_sub_le hδ (hmδ x h2 j) ((ha r hr.1).trans_le hr.2.le)).trans_eq ?_)
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha r hr.1]
        have h4 : ‖F r x‖ = r⁻¹ * (Z * |∑ j, (1 / ‖pos x j - p‖ - 1 / ‖pos x j - p - a r‖)| *
            |m x| * s.totalDensity x) := by
          simp only [F, attractionChange_of_atom hp, norm_mul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hr.1, abs_of_nonneg hd, abs_of_pos hZ0, ← hZ]
        rw [h4]
        have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hZ0.le) (hM x) (abs_nonneg _)
          (by have := hr.1; positivity)
        calc _ ≤ r⁻¹ * (Z * (n * (r * (2 * δ ^ 2)⁻¹)) * M * s.totalDensity x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hd) (inv_pos.2 hr.1).le
          _ = _ := by
              have := hr.1.ne'
              field_simp
    · refine ae_of_all _ fun x => ?_
      rcases eq_or_ne (m x) 0 with h2 | h2
      · simp only [F, h2, mul_zero, zero_mul, tendsto_const_nhds]
      · have h3 : ∀ j, pos x j - p ≠ 0 := fun j => norm_pos_iff.1 (by linarith [hmδ x h2 j])
        have h4 := ((tendsto_finsetSum Finset.univ fun j _ => tendsto_sub_div (h3 j) i).const_mul
          Z).mul_const (m x * s.totalDensity x)
        refine (h4.congr fun r => ?_).trans_eq ?_
        · simp only [F, a, attractionChange_of_atom hp, ← Finset.mul_sum, ← hZ]
          ring
        · rw [Finset.sum_neg_distrib]
          congr 1
          ring
  -- the limit by the inequality of Cauchy and Schwarz
  obtain ⟨C, hC⟩ := s.sq_integral_attractionChange_le hE hs hm hsymm
  have h2 : Tendsto (fun r => (∫ x, F r x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (s.tendsto_excess_shift hE hs hp h i).const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero (fun r => sq_nonneg _) (fun r => ?_) h3
    simp only [F]
    rw [integral_const_mul, mul_pow, inv_pow, ← mul_div_assoc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  have h3 := tendsto_nhds_unique (h1.pow 2) h2
  rw [integral_const_mul, sq_eq_zero_iff, mul_eq_zero] at h3
  exact h3.resolve_left (neg_ne_zero.2 hZ0.ne')

end State

/-- A symmetric cutoff: it is zero when one electron is close to `p`, and far from the origin. -/
private def cutoff (p : R3) (k : ℕ) (x : Config n) : ℝ :=
  (∏ j, Real.smoothTransition (k ^ 2 * ‖pos x j - p‖ ^ 2 - 1)) * Real.smoothTransition (k - ‖x‖ ^ 2)

private lemma cutoff_ne_zero {k : ℕ} {x : Config n} (h : cutoff p k x ≠ 0) :
    (∀ j, 1 < k ^ 2 * ‖pos x j - p‖ ^ 2) ∧ ‖x‖ ^ 2 < k := by
  refine ⟨fun j => ?_, ?_⟩
  · by_contra! hj
    refine h (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _)
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · by_contra! hj
    exact h (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith)))

private lemma cutoff_nonneg (k : ℕ) (x : Config n) : 0 ≤ cutoff p k x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)

private lemma exists_cutoff_pos {x : Config n} (hx : ∀ j, pos x j - p ≠ 0) :
    ∃ k : ℕ, 0 < cutoff p k x := by
  have h1 : ∀ j, ∀ᶠ k : ℕ in atTop, 1 < (k : ℝ) ^ 2 * ‖pos x j - p‖ ^ 2 := fun j => by
    have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * ‖pos x j - p‖ ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (pow_pos (norm_pos_iff.2 (hx j)) 2)
    exact h2.eventually_gt_atTop 1
  obtain ⟨k, hk, hk'⟩ := ((eventually_all.2 h1).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (‖x‖ ^ 2))).exists
  exact ⟨k, mul_pos (Finset.prod_pos fun j _ => Real.smoothTransition.pos_of_pos (by
    linarith [hk j])) (Real.smoothTransition.pos_of_pos (by linarith))⟩

private lemma contDiff_cutoff (k : ℕ) : ContDiff ℝ ∞ (cutoff p k : Config n → ℝ) := by
  have h1 : ∀ j, ContDiff ℝ ∞ fun x : Config n => ‖pos x j - p‖ ^ 2 := fun j =>
    ((posL j).contDiff.sub contDiff_const).norm_sq ℝ
  refine (contDiff_prod fun j _ => Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (h1 j)).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

/-- The force in the direction `i` with the cutoff. -/
private lemma isTest_cutoff_mul (k : ℕ) (i : Fin 3) :
    IsTest fun x : Config n => cutoff p k x * ∑ j, unitField (pos x j - p) i := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : ∀ j, pos x j - p ≠ 0
    · refine (contDiff_cutoff k).contDiffAt.mul (ContDiffAt.sum fun j _ => ?_)
      have h1 : ContDiffAt ℝ ∞ (fun x : Config n => pos x j - p) x :=
        ((posL j).contDiff.sub contDiff_const).contDiffAt
      have h2 : ContDiffAt ℝ ∞ unitField (pos x j - p) :=
        (((contDiffAt_norm ℝ (hx j)).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.2 (hx j)))).smul
          contDiffAt_id
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (h2.comp x h1)
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      have h1 : ∀ᶠ y : Config n in 𝓝 x, (k : ℝ) ^ 2 * ‖pos y j - p‖ ^ 2 < 1 := by
        have h2 : Continuous fun y : Config n => (k : ℝ) ^ 2 * ‖pos y j - p‖ ^ 2 :=
          (((continuous_pos j).sub continuous_const).norm.pow 2).const_mul _
        refine h2.continuousAt.eventually_lt continuousAt_const ?_
        rw [hj, norm_zero]
        norm_num
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [h1] with y hy
      rw [mul_eq_zero]
      left
      by_contra h2
      exact hy.not_gt ((cutoff_ne_zero h2).1 j)
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Config n) (k + 1)) fun x hx => ?_
    have h1 := (cutoff_ne_zero (left_ne_zero_of_mul hx)).2
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg x, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma IsTest.isBoundedSmooth {f : Config n → ℝ} (hf : IsTest f) : IsBoundedSmooth f := by
  refine ⟨hf.smooth, hf.compact.exists_bound_of_continuous hf.smooth.continuous, ?_⟩
  choose C hC using fun q => (hf.partialDeriv q).compact.exists_bound_of_continuous
    (hf.partialDeriv q).smooth.continuous
  exact ⟨∑ q, |C q|, fun q x => (hC q x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ q)))⟩

private lemma cutoff_permute (k : ℕ) (π : Equiv.Perm (Fin n)) (x : Config n) :
    cutoff p k (permute π x) = cutoff p k x := by
  simp only [cutoff, pos_permute]
  rw [Equiv.prod_comp π fun j => Real.smoothTransition (k ^ 2 * ‖pos x j - p‖ ^ 2 - 1),
    ← permuteL_apply, LinearIsometryEquiv.norm_map]

/-- **No zero at the only nucleus.** -/
theorem State.not_vanishesAt_nucleus (s : State mol (n + 1)) {E : ℝ}
    (hE : (E : EReal) ≤ groundEnergy mol (n + 1)) (hs : s.excess E = 0) (h1 : s.normSq ≠ 0)
    (h0 : 0 < mol.numNuclei) (hp : ∀ a, mol.position a = p) : ¬ VanishesAt p s.ψ := by
  intro h
  let W : Fin 3 → Config (n + 1) → ℝ := fun i x => ∑ j, unitField (pos x j - p) i
  have h2 : ∀ i (k : ℕ), ∀ᵐ x, cutoff p k x * W i x ^ 2 * s.totalDensity x = 0 := fun i k => by
    let m : Config (n + 1) → ℝ := fun x => cutoff p k x * W i x
    have hm : IsTest m := isTest_cutoff_mul k i
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ae_of_all _ fun x => ?_
      have : cutoff p 0 x = 0 := by
        by_contra h3
        have := (cutoff_ne_zero h3).2
        rw [Nat.cast_zero] at this
        exact this.not_ge (sq_nonneg _)
      rw [this, zero_mul, zero_mul]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h3 : ∀ x, m x ≠ 0 → ∀ j, 2 * (1 / (2 * k) : ℝ) ≤ ‖pos x j - p‖ := fun x hx j => by
      have h4 := (cutoff_ne_zero (left_ne_zero_of_mul hx)).1 j
      rw [← mul_pow] at h4
      have h5 := (one_lt_sq_iff₀ (by positivity)).1 h4
      rw [show 2 * (1 / (2 * k) : ℝ) = 1 / k by field_simp, div_le_iff₀ hk0, mul_comm]
      exact h5.le
    obtain ⟨h4, h5⟩ := s.integral_force_eq_zero hE hs h0 hp h i hm.isBoundedSmooth
      (fun π x => by
        simp only [m, W, cutoff_permute, pos_permute]
        rw [Equiv.sum_comp π fun j => unitField (pos x j - p) i]) (by positivity) h3
    have h6 : ∀ x, m x * (∑ j, unitField (pos x j - p) i) * s.totalDensity x =
        cutoff p k x * W i x ^ 2 * s.totalDensity x := fun x => by
      simp only [m, W]
      ring
    simp only [h6] at h4 h5
    exact (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (mul_nonneg (cutoff_nonneg k x)
      (sq_nonneg _)) (s.totalDensity_nonneg x)) h4).1 h5
  have h3 : ∀ᵐ x, s.totalDensity x = 0 := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h2 i), ae_pos_ne p,
      ae_sum_unitField_ne_zero (n := n) p] with x hx hx1 hx2
    by_contra h4
    obtain ⟨k, hk⟩ := exists_cutoff_pos hx1
    refine hx2 (PiLp.ext fun i => ?_)
    have h5 := hx i k
    rw [mul_eq_zero, or_iff_left h4, mul_eq_zero, or_iff_right hk.ne', sq_eq_zero_iff] at h5
    simpa [W] using h5
  exact h1 (s.normSq_eq.trans (integral_eq_zero_of_ae h3))

end MolecularGround
