module

public import MolecularGround.Analysis.DecayingFunctions
public import MolecularGround.Analysis.SeriesParameter
import Mathlib.Tactic.Abel

/-!
# Solutions of the equation at a root

A solution of the equation at one number `t₀`, whose series vanish at the origin for `η = 0`, gives
a solution that is a series in `t`, unless `t₀` is one of finitely many exceptions
(`exists_isLevelSolution`).
-/

open MeasureTheory Filter

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b : ℝ}

/-- A continuous solution with a weight is in `H²` with this weight. -/
theorem IsWeakSolution.isWeightedH2 (hR : ReducedInverse) {t : ℝ} (ht : 0 ≤ t) {L : ℂ}
    {u g : R3 → ℂ} (h : IsWeakSolution mol L u g) (hu : Continuous u) (hut : HasWeight t u)
    (hgt : HasWeight t g) : IsWeightedH2 t u := by
  obtain ⟨_, _, he⟩ := exists_regular hR mol ht
  obtain ⟨v, hv, hv2, hvu, -⟩ := he L _ _ ((solves_toWeighted_iff ht hut hgt).2 h)
  rwa [← (hv.ae_eq_iff_eq volume hu).1 (ae_eq_of_toWeighted_eq hv2.1 hut hvu)]

variable {d : ℕ} {L : ℕ → LevelOperator d} {P S : expDecaying →ₗ[ℂ] expDecaying}

theorem iterate_shiftedDeriv_coe {F : LevelSeries d} {W : ℤ → ℕ → expDecaying} {r : ℤ}
    {δ : Fin d →₀ ℕ} (h : ∀ k a, F r δ k a = (W k a).1) (n : ℕ) (k : ℤ) (a : ℕ) (y : R3) :
    (shiftedDeriv 0)^[n] F r δ k a y = ((seriesD ^ n) W k a).1 y := by
  induction n generalizing k a with
  | zero => exact congrFun (h k a) y
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    change _ = (seriesDeriv 0 ((seriesD ^ n) W) k a).1 y
    rw [shiftedDeriv, ih, ih, ih, seriesDeriv_zero_apply]
    simp

/-- The solution up to the order `J`, with values in the functions of `y`. -/
def cutSeries (J : ℕ) (f : ℕ → ℤ → Coefficients d expDecaying) (j : ℕ) : LevelSeries d :=
  fun r δ k a => if j + ∑ i, δ i ≤ J then (f j r δ k a).1 else 0

theorem apply_cutSeries (hL : IsLevelOperator L) {J : ℕ} {f : ℕ → ℤ → Coefficients d expDecaying}
    (hf : ∀ j, ∀ᶠ N : ℤ in atBot, ∀ r < N, f j r = 0) {j i : ℕ} (hij : i ≤ j) (r : ℤ)
    {δ : Fin d →₀ ℕ} (hδ : j + ∑ i, δ i ≤ J) (k : ℤ) (a : ℕ) (y : R3) :
    (L i).apply 0 (cutSeries J f (j - i)) r δ k a y =
      (∑ᶠ x, termMap x (mulPolynomial (L i x)) (f (j - i) (r - x.tPower)) δ k a).1 y := by
  have h0 : mulPolynomial 0 = 0 := by
    ext g y
    simp [mulPolynomial, evalAt]
  let ev : expDecaying →ₗ[ℂ] ℂ := LinearMap.proj y ∘ₗ expDecaying.subtype
  change _ = ev _
  rw [map_finsum ev (termMap_finite h0 hL (hf (j - i)) i r δ k a), LevelOperator.apply]
  refine finsum_congr fun x => ?_
  split_ifs with h
  swap
  · rw [termMap_eq_zero h, map_zero]
  by_cases hx : L i x = 0
  · rw [hx, termMap_apply h, h0]
    simp
  have h1 := hL.jetOrder_le i x hx
  have h2 : j - i + ∑ l, (δ - x.jetPower + x.jetOrder) l ≤ J := by
    have h3 : ∑ l, (δ - x.jetPower + x.jetOrder) l ≤ ∑ l, δ l + ∑ l, x.jetOrder l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ => Nat.add_le_add_right (Nat.sub_le _ _) _
    omega
  rw [iterate_shiftedDeriv_coe (fun k a => ite_eq_left h2), termMap_apply h, map_smul]
  exact mul_assoc _ _ _

/-- **Series in `t` from one value of `t`.** For all but finitely many `t₀`, a solution at `t = t₀`
whose series vanish at the origin for `η = 0` comes from a solution that is a series in `t`. -/
theorem exists_isLevelSolution (hR : ReducedInverse) (hb : b < 0) (hO : OneElectronLevels)
    (hPS : IsReducedPair mol b P S) (hL : IsLevelOperator L)
    (hG : ∀ i, ∀ᶠ C : ℤ in atTop, ∀ x, L i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C) (J : ℕ) :
    ∃ Z : Finset ℂ, 0 ∈ Z ∧ ∀ t₀ ∉ Z, ∀ F, IsValueSolution P S mulPolynomial L t₀ J F →
      (∀ j ≤ J, ∀ k a, (F j 0 k a).1 0 = 0) → ∃ F', IsLevelSolution mol L b b J F' ∧
        {r | F' 0 r 0 0 0 ≠ 0}.Finite ∧ ∑ᶠ r : ℤ, t₀ ^ r • F' 0 r 0 0 0 = (F 0 0 0 0).1 := by
  have h0 : mulPolynomial 0 = 0 := by
    ext g y
    simp [mulPolynomial, evalAt]
  obtain ⟨n, u, l, hP⟩ := hPS.finiteRank
  obtain ⟨Z, hZ0, hZ⟩ := exists_series_of_value hPS.idem hPS.inverse_projection
    hPS.projection_inverse h0 hL hG hP (LinearMap.proj 0 ∘ₗ expDecaying.subtype) J
  refine ⟨Z, hZ0, fun t₀ ht F hF hF0 => ?_⟩
  obtain ⟨f, hf, hf0, hfin, hval, hmem⟩ := hZ t₀ ht F hF hF0
  have hfast : ∀ j r δ k a, (f j r δ k a).1 ∈ fastDecaying b :=
    hmem ((fastDecaying b).comap expDecaying.subtype)
      (fun x => (hPS.isInLevel x).mem_fastDecaying hO hb) hPS.mem_fastDecaying
      fun p x hx => mulPolynomial_mem p hx
  -- the equation in the weak form
  have hweak : ∀ j r δ k a, IsWeakSolution mol b (f j r δ k a).1 (-(seriesDeriv 0 (f j r δ) k a +
      seriesSource mulPolynomial L f j r δ k a)).1 := fun j r δ k a => by
    rw [hPS.isWeakSolution_iff]
    have h1 := hf.equation j r δ k a
    rw [firstOperator, ← eq_sub_iff_add_eq] at h1
    rw [h1, map_neg, map_neg, map_add, map_add]
    abel
  have hsrc : ∀ j r δ k a, (-(seriesDeriv 0 (f j r δ) k a +
      seriesSource mulPolynomial L f j r δ k a)).1 ∈ fastDecaying b := fun j r δ k a => by
    let E₀ := (fastDecaying b).comap expDecaying.subtype
    have hD : ∀ j r δ (n : ℕ) k a, (seriesD ^ n) (f j r δ) k a ∈ E₀ := fun j r δ =>
      seriesD_pow_mem (Z := fun _ _ => E₀) (fun k a => ⟨le_rfl, le_rfl⟩) (hfast j r δ)
    refine E₀.neg_mem (E₀.add_mem (hD j r δ 1 k a) (E₀.sum_mem fun i _ => ?_))
    refine finsum_induction (· ∈ E₀) E₀.zero_mem (fun _ _ => E₀.add_mem) fun x => ?_
    by_cases hx : x.jetPower ≤ δ
    · rw [termMap_apply hx]
      exact E₀.smul_mem _ (mulPolynomial_mem _ (hD _ _ _ _ _ _))
    · rw [termMap_eq_zero hx]
      exact E₀.zero_mem
  have hlead : ∀ r, cutSeries J f 0 r 0 0 0 = (f 0 r 0 0 0).1 := fun r => ite_eq_left (by simp)
  refine ⟨cutSeries J f, ⟨?_, fun j hj r => ?_, fun j hj r δ k a => ?_, ?_, fun r δ => ⟨?_, ?_⟩,
    fun j hj r δ k a hδ η hη => ?_, fun j hj r k a => ?_⟩, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := ((eventually_all_finset (Finset.range (J + 1))).2 fun j _ =>
      hf.bddBelow j).exists
    refine ⟨N, fun j hj r hr => ?_⟩
    funext δ k a
    simp only [cutSeries, hN j (Finset.mem_range.2 (by omega)) r hr]
    exact ite_self _
  · obtain ⟨C, hC⟩ := (hf.growth j).exists
    let m : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => J
    obtain ⟨A, hA⟩ := ((eventually_all_finset (Finset.Iic m)).2 fun δ _ => hf.log j r δ).exists
    refine ⟨C.toNat + A, fun δ k a hka => ?_⟩
    simp only [cutSeries]
    split_ifs with hδ
    swap
    · rfl
    have hδ' : δ ∈ Finset.Iic m := Finset.mem_Iic.2 fun i => by
      have := Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change δ i ≤ J
      omega
    have h1 : f j r δ k a = 0 := by
      rcases hka with h | h
      · have := abs_nonneg r
        exact hC r δ k a (by omega)
      · exact hA δ hδ' k a (by omega)
    rw [h1]
    rfl
  · simp only [cutSeries]
    split_ifs
    exacts [(f j r δ k a).2.1, continuous_zero]
  · have h1 : 0 < √(-2 * b) := Real.sqrt_pos.2 (by linarith)
    have h2 := half_lt_self h1
    refine ⟨_, half_pos h1, fun j _ r δ k a => ?_⟩
    simp only [cutSeries]
    split_ifs
    · exact (hweak j r δ k a).isWeightedH2 hR (half_pos h1).le (f j r δ k a).2.1
        ((hfast j r δ k a).2 _ h2) ((hsrc j r δ k a).2 _ h2)
    · exact (isWeakSolution_level (mol := mol) (b := b) (Or.inl rfl)).isWeightedH2 hR
        (half_pos h1).le continuous_zero hasWeight_zero hasWeight_zero
  · simp only [cutSeries]
    split_ifs
    · rw [hf.leading hPS.idem hPS.inverse_projection hPS.projection_inverse, ite_eq_left ⟨rfl, rfl⟩]
      exact hPS.isInLevel _
    · exact Or.inl rfl
  · intro k a hka
    have h1 := hf.leading hPS.idem hPS.inverse_projection hPS.projection_inverse r δ k a
    rw [ite_eq_right (by tauto)] at h1
    simp only [cutSeries, h1]
    exact ite_self _
  · have hu := memLp_of_mem_expDecaying (f j r δ k a).2
    have hg := memLp_of_mem_expDecaying (-(seriesDeriv 0 (f j r δ) k a +
      seriesSource mulPolynomial L f j r δ k a)).2
    have h1 := (isWeakSolution_iff hu hg).1 (hweak j r δ k a) η hη
    have h2 : MemLp (fun y => mol.oneElectron η y - b * η y) 2 volume :=
      (by simpa using hη.memLp_oneElectron mol 0 : MemLp (mol.oneElectron η) 2 volume).sub
        (hη.memLp.const_mul b)
    rw [← sub_eq_zero, ← integral_sub (L2Limit.integrable_smul h2 hu)
      (L2Limit.integrable_smul hη.memLp hg)] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h3 : cutSeries J f j r δ k a = (f j r δ k a).1 := ite_eq_left hδ
    have h4 : shiftedDeriv 0 (cutSeries J f j) r δ k a y = (seriesDeriv 0 (f j r δ) k a).1 y :=
      iterate_shiftedDeriv_coe (fun k a => ite_eq_left hδ) 1 k a y
    have h5 : ∑ i ∈ Finset.Icc 1 j, (L i).apply (b - b) (cutSeries J f (j - i)) r δ k a y =
        (seriesSource mulPolynomial L f j r δ k a).1 y := by
      rw [sub_self, seriesSource, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hi =>
        apply_cutSeries hL hf.bddBelow (Finset.mem_Icc.1 hi).2 r hδ k a y
    beta_reduce
    rw [h3, h4, h5]
    change _ = _ - η y • -((seriesDeriv 0 (f j r δ) k a).1 y +
      (seriesSource mulPolynomial L f j r δ k a).1 y)
    rw [smul_neg, sub_neg_eq_add]
  · simp only [cutSeries]
    split_ifs
    exacts [hf0 j hj r k a, rfl]
  · refine hfin.subset fun r hr h => hr ?_
    rw [hlead, h]
    rfl
  · simp only [hlead, ← hval]
    have h1 : (Function.support fun r : ℤ => t₀ ^ r • f 0 r 0 0 0).Finite :=
      hfin.subset fun r hr h => hr (by beta_reduce; rw [h, smul_zero])
    exact (map_finsum expDecaying.subtype h1).symm

end MolecularGround
