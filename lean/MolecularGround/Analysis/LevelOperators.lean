module

public import MolecularGround.Analysis.PowerKernel
public import MolecularGround.Analysis.SeriesTransform
public import MolecularGround.Analysis.WeightedSpace
public import MolecularGround.Statements.Levels

/-!
# The operators of the equation in spaces with a weight

A polynomial maps the functions with the weight `e^{t|y|}` to functions with a smaller weight. So an
operator `∑ P(y) tʳ η^κ s^{p/2} (∂/∂s)^j (∂/∂η)^ν` acts on the coefficients of a series as a finite
sum of bounded operators.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

variable {t t' : ℝ} {d : ℕ}

/-! ### Polynomials -/

/-- The value of a polynomial at a point of space. -/
def evalAt (P : MvPolynomial (Fin 3) ℂ) (y : R3) : ℂ := MvPolynomial.eval (fun i => (y i : ℂ)) P

theorem continuous_evalAt (P : MvPolynomial (Fin 3) ℂ) : Continuous (evalAt P) := by
  unfold evalAt
  have h := P.continuous_eval
  exact h.comp (by fun_prop)

theorem exists_evalAt_le (P : MvPolynomial (Fin 3) ℂ) : ∀ ε > 0, ∃ C : ℝ, ∀ y : R3,
    ‖evalAt P y‖ ≤ C * Real.exp (ε * ‖y‖) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine fun ε hε => ⟨‖a‖, fun y => ?_⟩
    rw [evalAt, MvPolynomial.eval_C]
    exact le_mul_of_one_le_right (norm_nonneg a) (Real.one_le_exp (by positivity))
  | add p q hp hq =>
    intro ε hε
    obtain ⟨C, hC⟩ := hp ε hε
    obtain ⟨C', hC'⟩ := hq ε hε
    refine ⟨C + C', fun y => ?_⟩
    rw [evalAt, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC y) (hC' y))
  | mul_X p i hp =>
    intro ε hε
    obtain ⟨C, hC⟩ := hp (ε / 2) (half_pos hε)
    refine ⟨C * (2 / ε), fun y => ?_⟩
    have h1 : ‖(y i : ℂ)‖ ≤ 2 / ε * Real.exp (ε / 2 * ‖y‖) := by
      rw [Complex.norm_real, div_mul_eq_mul_div, le_div_iff₀ hε]
      have h2 := PiLp.norm_apply_le y i
      have h3 := Real.add_one_le_exp (ε / 2 * ‖y‖)
      nlinarith
    rw [evalAt, map_mul, MvPolynomial.eval_X, norm_mul,
      show ε * ‖y‖ = ε / 2 * ‖y‖ + ε / 2 * ‖y‖ by ring, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (hC y) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC y))

/-- Multiplication by a polynomial is bounded from a space with a weight to every space with a
smaller weight. -/
theorem exists_mulPolynomial (ht : t' < t) (P : MvPolynomial (Fin 3) ℂ) :
    ∃ M : 𝓗 →L[ℂ] 𝓗, ∀ u, HasWeight t u → HasWeight t' (fun y => evalAt P y • u y) ∧
      toWeighted t' (fun y => evalAt P y • u y) = M (toWeighted t u) := by
  obtain ⟨C, hC⟩ := exists_evalAt_le P (t - t') (sub_pos.2 ht)
  have h1 : ∀ (u : R3 → ℂ) y, ‖Real.exp (t' * ‖y‖) • evalAt P y • u y‖ ≤
      C * ‖Real.exp (t * ‖y‖) • u y‖ := fun u y => by
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _),
      show t * ‖y‖ = t' * ‖y‖ + (t - t') * ‖y‖ by ring, Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg (u y)))
      (Real.exp_nonneg (t' * ‖y‖))
    linarith
  have h2 : ∀ u, HasWeight t u → HasWeight t' fun y => evalAt P y • u y := fun u hu => by
    have hu' := (hu.mono ht.le).aestronglyMeasurable
    refine MemLp.of_le_mul hu ?_ (ae_of_all _ (h1 u))
    simp_rw [smul_comm _ (evalAt P _)]
    exact (continuous_evalAt P).aestronglyMeasurable.smul hu'
  let f : 𝓗 → 𝓗 := fun U => toWeighted t' fun y => evalAt P y • ofWeighted t U y
  have h3 : ∀ u, HasWeight t u → toWeighted t' (fun y => evalAt P y • u y) = f (toWeighted t u) :=
    fun u hu => toWeighted_congr ((ofWeighted_toWeighted hu).mono fun y hy => by
      simp only [hy])
  refine ⟨LinearMap.mkContinuous
    { toFun := f
      map_add' := fun U V => ?_
      map_smul' := fun c U => ?_ } C fun U => ?_, fun u hu => ⟨h2 u hu, h3 u hu⟩⟩
  · have hU := hasWeight_ofWeighted (t := t) U
    have hV := hasWeight_ofWeighted (t := t) V
    conv_lhs => rw [← toWeighted_ofWeighted (t := t) U, ← toWeighted_ofWeighted (t := t) V,
      ← toWeighted_add hU hV, ← h3 _ (hU.add hV)]
    simp only [smul_add]
    exact toWeighted_add (h2 _ hU) (h2 _ hV)
  · have hU := hasWeight_ofWeighted (t := t) U
    conv_lhs => rw [← toWeighted_ofWeighted (t := t) U, ← toWeighted_const_smul hU,
      ← h3 _ (hU.const_smul c)]
    simp only [smul_comm _ c]
    exact toWeighted_const_smul (h2 _ hU) c
  · have hU := hasWeight_ofWeighted (t := t) U
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_toWeighted (h2 _ hU)] with y hy
    change ‖f U y‖ ≤ _
    rw [hy]
    refine (h1 _ y).trans (le_of_eq ?_)
    rw [exp_smul_ofWeighted]

/-! ### The terms of an operator -/

/-- The finitely many terms of an operator that matter for the coefficient of `tʳ η^δ`, if the
series contains no power of `t` below `N`. -/
theorem exists_terms {L : ℕ → LevelOperator d} (hL : IsLevelOperator L) (N : ℤ) (i : ℕ) (r : ℤ)
    (δ : Fin d →₀ ℕ) : ∃ T : Finset (OperatorExponents d), ∀ x, x ∈ T ↔
      L i x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower := by
  obtain ⟨N', hN'⟩ := hL.bddBelow i
  have h1 : (⋃ q ∈ Finset.Icc N' (r - N) ×ˢ Finset.Iic δ,
      {x | L i x ≠ 0 ∧ x.tPower = q.1 ∧ x.jetPower = q.2}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun q _ => hL.finite i q.1 q.2
  have h2 : {x | L i x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower}.Finite := h1.subset fun x hx => by
    simp only [Set.mem_iUnion]
    refine ⟨(x.tPower, x.jetPower), ?_, hx.1, rfl, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Iic]
    exact ⟨⟨hN' x hx.1, by have := hx.2.2; omega⟩, hx.2.1⟩
  exact ⟨h2.toFinset, fun x => by simp⟩

/-- The factor from the derivatives of the powers of `η`. -/
def jetFactor (δ : Fin d →₀ ℕ) (x : OperatorExponents d) : ℂ :=
  (∏ i, ((δ - x.jetPower + x.jetOrder) i).descFactorial (x.jetOrder i) : ℕ)

theorem iterate_shiftedDeriv (β : ℝ) (n : ℕ) (W : LevelSeries d)
    (hW : ∀ r δ k a, HasWeight t (W r δ k a)) (r : ℤ) (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) :
    HasWeight t ((shiftedDeriv β)^[n] W r δ k a) ∧
      toWeighted t ((shiftedDeriv β)^[n] W r δ k a) =
        (seriesDeriv β)^[n] (fun k a => toWeighted t (W r δ k a)) k a := by
  induction n generalizing k a with
  | zero => exact ⟨hW r δ k a, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have h1 := (ih (k + 2) a).1.const_smul ((k : ℂ) / 2 + 1)
    have h2 := (ih (k + 2) (a + 1)).1.const_smul ((a : ℂ) + 1)
    have h3 := (ih k a).1.const_smul (-β)
    have h4 : shiftedDeriv β ((shiftedDeriv β)^[n] W) r δ k a = fun y =>
        (((k : ℂ) / 2 + 1) • (shiftedDeriv β)^[n] W r δ (k + 2) a y +
          ((a : ℂ) + 1) • (shiftedDeriv β)^[n] W r δ (k + 2) (a + 1) y) +
          (-β : ℂ) • (shiftedDeriv β)^[n] W r δ k a y := by
      funext y
      simp only [shiftedDeriv, smul_eq_mul]
      ring
    rw [h4]
    refine ⟨(h1.add h2).add h3, ?_⟩
    rw [toWeighted_add (h1.add h2) h3, toWeighted_add h1 h2, toWeighted_const_smul (ih _ _).1,
      toWeighted_const_smul (ih _ _).1, toWeighted_const_smul (ih _ _).1, (ih _ _).2, (ih _ _).2,
      (ih _ _).2, seriesDeriv, neg_smul, sub_eq_add_neg]

theorem iterate_shiftedDeriv_eq_zero (β : ℝ) (n : ℕ) (W : LevelSeries d) {r : ℤ} (hW : W r = 0) :
    (shiftedDeriv β)^[n] W r = 0 := by
  induction n with
  | zero => exact hW
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    funext δ k a y
    simp [shiftedDeriv, ih]

/-- **An operator on the coefficients.** -/
theorem LevelOperator.toWeighted_apply {L : LevelOperator d} (β : ℝ) {W : LevelSeries d}
    (hW : ∀ r δ k a, HasWeight t (W r δ k a)) {N : ℤ} (hN : ∀ r < N, W r = 0) {r : ℤ}
    {δ : Fin d →₀ ℕ} {T : Finset (OperatorExponents d)}
    (hT : ∀ x, x ∈ T ↔ L x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower)
    {M : MvPolynomial (Fin 3) ℂ → 𝓗 →L[ℂ] 𝓗}
    (hM : ∀ P u, HasWeight t u → HasWeight t' (fun y => evalAt P y • u y) ∧
      toWeighted t' (fun y => evalAt P y • u y) = M P (toWeighted t u)) (k : ℤ) (a : ℕ) :
    HasWeight t' (L.apply β W r δ k a) ∧ toWeighted t' (L.apply β W r δ k a) =
      ∑ x ∈ T, (jetFactor δ x • M (L x)) ((seriesDeriv β)^[x.sOrder] (fun k a => toWeighted t
        (W (r - x.tPower) (δ - x.jetPower + x.jetOrder) k a)) (k - x.sPower) a) := by
  have h1 : L.apply β W r δ k a = fun y => ∑ x ∈ T, jetFactor δ x • evalAt (L x) y •
      (shiftedDeriv β)^[x.sOrder] W (r - x.tPower) (δ - x.jetPower + x.jetOrder) (k - x.sPower)
        a y := by
    funext y
    rw [LevelOperator.apply, finsum_eq_sum_of_support_subset (s := T)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [ite_eq_left ((hT x).1 hx).2.1, mul_assoc]
      rfl
    · intro x hx
      rw [Finset.mem_coe, hT]
      rw [Function.mem_support] at hx
      refine ⟨fun h => hx ?_, by_contra fun h => hx (ite_eq_right h), by_contra fun h => hx ?_⟩
      · simp [h]
      · simp [iterate_shiftedDeriv_eq_zero β x.sOrder W (hN _ (not_le.1 h))]
  have h2 := fun x : OperatorExponents d => iterate_shiftedDeriv β x.sOrder W hW (r - x.tPower)
    (δ - x.jetPower + x.jetOrder) (k - x.sPower) a
  have h3 := HasWeight.sum T fun x _ => (hM (L x) _ (h2 x).1).1.const_smul (jetFactor δ x)
  rw [h1]
  refine ⟨h3.1, h3.2.trans (Finset.sum_congr rfl fun x _ => ?_)⟩
  rw [toWeighted_const_smul (hM (L x) _ (h2 x).1).1, (hM (L x) _ (h2 x).1).2, (h2 x).2]
  rfl

/-- **The transform of an operator** without derivatives, applied to a series that does not depend
on `s`. -/
theorem LevelOperator.toWeighted_transform {L : LevelOperator d} {β : ℝ} {W : LevelSeries d}
    (hW : ∀ r δ, HasWeight t (W r δ 0 0)) {N : ℤ} (hN : ∀ r < N, W r = 0) {r : ℤ}
    {δ : Fin d →₀ ℕ} {T : Finset (OperatorExponents d)}
    (hT : ∀ x, x ∈ T ↔ L x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower)
    {M : MvPolynomial (Fin 3) ℂ → 𝓗 →L[ℂ] 𝓗}
    (hM : ∀ P u, HasWeight t u → HasWeight t' (fun y => evalAt P y • u y) ∧
      toWeighted t' (fun y => evalAt P y • u y) = M P (toWeighted t u)) :
    HasWeight t' (L.transform β W r δ) ∧ toWeighted t' (L.transform β W r δ) =
      ∑ x ∈ T, M (L x) (powerKernel β 0 (0 - x.sPower / 2) •
        toWeighted t (W (r - x.tPower) (δ - x.jetPower) 0 0)) := by
  have h1 : L.transform β W r δ = fun y => ∑ x ∈ T, powerKernel β 0 (0 - x.sPower / 2) •
      evalAt (L x) y • W (r - x.tPower) (δ - x.jetPower) 0 0 y := by
    funext y
    rw [LevelOperator.transform, finsum_eq_sum_of_support_subset (s := T)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [ite_eq_left ((hT x).1 hx).2.1, mul_assoc, div_eq_mul_inv, powerKernel, zero_sub, neg_div]
      rfl
    · intro x hx
      rw [Finset.mem_coe, hT]
      rw [Function.mem_support] at hx
      refine ⟨fun h => hx ?_, by_contra fun h => hx (ite_eq_right h), by_contra fun h => hx ?_⟩
      · simp [h]
      · simp [hN _ (not_le.1 h)]
  have h3 := HasWeight.sum T fun x _ => (hM (L x) _ (hW (r - x.tPower)
    (δ - x.jetPower))).1.const_smul (powerKernel β 0 (0 - x.sPower / 2))
  rw [h1]
  refine ⟨h3.1, h3.2.trans (Finset.sum_congr rfl fun x _ => ?_)⟩
  rw [toWeighted_const_smul (hM (L x) _ (hW _ _)).1, (hM (L x) _ (hW _ _)).2, map_smul]

/-! ### The equation -/

/-- **The equation of the series** in the spaces with the weights `τ 0, …, τ j`. -/
theorem solves_iff_equation {L : ℕ → LevelOperator d} {mol : Molecule} {β γ : ℝ}
    {W : ℕ → LevelSeries d} {τ : ℕ → ℝ} {j : ℕ} (hτ : 0 ≤ τ j)
    (hW : ∀ i ≤ j, ∀ r δ k a, HasWeight (τ i) (W i r δ k a)) {N : ℤ}
    (hN : ∀ i ≤ j, ∀ r < N, W i r = 0) {T : ℕ → ℤ → (Fin d →₀ ℕ) → Finset (OperatorExponents d)}
    (hT : ∀ i r δ x, x ∈ T i r δ ↔ L i x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower)
    {M : ℕ → MvPolynomial (Fin 3) ℂ → 𝓗 →L[ℂ] 𝓗}
    (hM : ∀ i < j, ∀ P u, HasWeight (τ i) u → HasWeight (τ j) (fun y => evalAt P y • u y) ∧
      toWeighted (τ j) (fun y => evalAt P y • u y) = M i P (toWeighted (τ i) u))
    (r : ℤ) (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) :
    Solves (operatorPairing mol (τ j)) (testPairing (τ j)) β (toWeighted (τ j) (W j r δ k a))
      (-seriesDeriv 0 (fun k a => toWeighted (τ j) (W j r δ k a)) k a -
        ∑ i ∈ Finset.Icc 1 j, ∑ x ∈ T i r δ, (jetFactor δ x • M (j - i) (L i x))
          ((seriesDeriv γ)^[x.sOrder] (fun k a => toWeighted (τ (j - i))
            (W (j - i) (r - x.tPower) (δ - x.jetPower + x.jetOrder) k a)) (k - x.sPower) a)) ↔
    ∀ η : R3 → ℝ, IsTest η → ∫ y, ((mol.oneElectron η y - β * η y) • W j r δ k a y +
      η y • (shiftedDeriv 0 (W j) r δ k a y +
        ∑ i ∈ Finset.Icc 1 j, (L i).apply γ (W (j - i)) r δ k a y)) = 0 := by
  have h1 := iterate_shiftedDeriv 0 1 (W j) (hW j le_rfl) r δ k a
  have h2 := fun i (hi : i ∈ Finset.Icc 1 j) => (L i).toWeighted_apply (t' := τ j) γ
    (hW (j - i) (Nat.sub_le j i)) (hN (j - i) (Nat.sub_le j i)) (hT i r δ)
    (hM (j - i) (by have := Finset.mem_Icc.1 hi; omega)) k a
  have h3 := HasWeight.sum (Finset.Icc 1 j) fun i hi => (h2 i hi).1
  simp only [Function.iterate_one] at h1
  have h4 := h1.1.add h3.1
  have h5 : -seriesDeriv 0 (fun k a => toWeighted (τ j) (W j r δ k a)) k a -
      ∑ i ∈ Finset.Icc 1 j, ∑ x ∈ T i r δ, (jetFactor δ x • M (j - i) (L i x))
        ((seriesDeriv γ)^[x.sOrder] (fun k a => toWeighted (τ (j - i))
          (W (j - i) (r - x.tPower) (δ - x.jetPower + x.jetOrder) k a)) (k - x.sPower) a) =
      toWeighted (τ j) fun y => (-1 : ℂ) • (shiftedDeriv 0 (W j) r δ k a y +
        ∑ i ∈ Finset.Icc 1 j, (L i).apply γ (W (j - i)) r δ k a y) := by
    rw [toWeighted_const_smul h4, toWeighted_add h1.1 h3.1, h1.2, h3.2,
      Finset.sum_congr rfl fun i hi => (h2 i hi).2, Complex.ofReal_zero]
    module
  rw [h5, solves_toWeighted_iff hτ (hW j le_rfl r δ k a) (h4.const_smul _),
    isWeakSolution_iff ((hW j le_rfl r δ k a).memLp hτ) ((h4.const_smul _).memLp hτ)]
  refine forall₂_congr fun η hη => ?_
  have h6 : MemLp (fun y => mol.oneElectron η y - β * η y) 2 volume := by
    simpa [sub_eq_add_neg] using hη.memLp_oneElectron mol (-β)
  rw [integral_add (L2Limit.integrable_smul h6 ((hW j le_rfl r δ k a).memLp hτ))
    (L2Limit.integrable_smul hη.memLp (h4.memLp hτ)), add_eq_zero_iff_eq_neg, ← integral_neg]
  simp only [neg_one_smul, smul_neg]

end MolecularGround
