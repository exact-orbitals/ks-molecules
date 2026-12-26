module
public import MolecularGround.Analysis.PairBoundedEndpoint
public import MolecularGround.Analysis.PairLaurentShiftUniform

/-!
# One bound for the logarithms on a compact set of directions

A Laurent section at one direction describes the function at all directions close by. So the
degree in the logarithm is locally bounded, and on a compact set of directions it has one bound.
-/

open Filter Topology Metric Polynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a finite sum of powers of `l` is equal to one with exponents at most `M`, then the terms
with larger exponents cancel. -/
lemma sum_mul_pow_eq_of_le {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → ℂ} {k : ι → ℕ}
    {d : κ → ℂ} {n : κ → ℕ} {M : ℕ} (hn : ∀ j, n j ≤ M)
    (h : ∀ l : ℝ, ∑ i, c i * (l : ℂ) ^ k i = ∑ j, d j * (l : ℂ) ^ n j) (l : ℝ) :
    ∑ i, (if k i ≤ M then c i * (l : ℂ) ^ k i else 0) = ∑ i, c i * (l : ℂ) ^ k i := by
  let P : ℂ[X] := ∑ i, C (c i) * X ^ k i
  let Q : ℂ[X] := ∑ j, C (d j) * X ^ n j
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
    rintro _ ⟨l, rfl⟩
    simpa [P, Q, eval_finsetSum] using h l
  have h1 : ∑ i, (if k i ≤ M then C (c i) * X ^ k i else 0) = P := by
    ext r
    by_cases hr : r ≤ M
    · simp only [P, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rfl
      · rw [coeff_C_mul_X_pow, ite_eq_right (by omega), coeff_zero]
    · rw [hPQ]
      simp only [Q, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j _
        rw [coeff_C_mul_X_pow, ite_eq_right (by have := hn j; omega)]
      · intro i _
        split_ifs with hi
        · rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
        · rfl
  have h2 := congrArg (eval (l : ℂ)) h1
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

namespace JointLaurentSection
variable {a : E}

lemma evalWithLog_eq_sum (G : JointLaurentSection E ℂ a) (b : E) (t l : ℝ) :
    G.evalWithLog b t l =
      ∑ j, ((G.angular j b * t ^ G.power j : ℝ) : ℂ) * G.analytic j (b, t) *
        (l : ℂ) ^ G.logPower j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The terms with at most `M` logarithms. -/
def truncateLog (G : JointLaurentSection E ℂ a) (M : ℕ) : JointLaurentSection E ℂ a where
  size := G.size
  angular j := if G.logPower j ≤ M then G.angular j else 0
  angular_smooth j := by
    split_ifs
    exacts [G.angular_smooth j, contDiffAt_const]
  analytic := G.analytic
  analytic_at := G.analytic_at
  power := G.power
  logPower j := if G.logPower j ≤ M then G.logPower j else 0

/-- If at every direction near `a` the function of the ratio alone has at most `M` logarithms,
then the terms with more than `M` logarithms cancel. -/
theorem hasLaurentLogBound (H : JointLaurentSection E ℂ a) {M : ℕ}
    (hG : ∀ᶠ b in 𝓝 a, ∃ G : JointLaurentSection E ℂ a, (∀ j, G.logPower j ≤ M) ∧
      (∀ j, AnalyticAt ℝ (G.analytic j) (b, 0)) ∧ G.eval b =ᶠ[𝓝[>] (0 : ℝ)] H.eval b) :
    HasLaurentLogBound (fun p => H.eval p.1 p.2) a M := by
  refine ⟨H.truncateLog M, fun j => ?_, ?_⟩
  · simp only [truncateLog]
    split_ifs with h
    exacts [h, Nat.zero_le _]
  have h1 : ∀ᶠ p in 𝓝 (a, (0 : ℝ)), ∀ j, AnalyticAt ℝ (H.analytic j) p :=
    eventually_all.2 fun j => (H.analytic_at j).eventually_analyticAt
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hmem {b : E} (hb : b ∈ ball a r) {t : ℝ} (ht : |t| < r) : (b, t) ∈ ball (a, (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hb ht
  have h2 : ∀ᶠ p in 𝓝 a ×ˢ 𝓝 (0 : ℝ), (p.1 ∈ ball a r ∧
      ∃ G : JointLaurentSection E ℂ a, (∀ j, G.logPower j ≤ M) ∧
        (∀ j, AnalyticAt ℝ (G.analytic j) (p.1, 0)) ∧
        G.eval p.1 =ᶠ[𝓝[>] (0 : ℝ)] H.eval p.1) ∧ |p.2| < r :=
    (Filter.Eventually.and (ball_mem_nhds a hr) hG).prod_mk
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr)))
  rw [← nhds_prod_eq] at h2
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
  rintro ⟨b, t⟩ ⟨⟨hb, G, hM, hGa, he⟩, ht⟩ ht0
  simp only at hb ht hGa he
  replace ht0 : 0 < t := ht0
  rw [abs_of_pos ht0] at ht
  have hH (j) (s : ℝ) (hs : s ∈ Set.Ioo 0 r) : AnalyticAt ℝ (H.analytic j) (b, s) :=
    h1 _ (hmem hb (by rw [abs_of_pos hs.1]; exact hs.2)) j
  let p : ℤ := -(∑ j, |G.power j| + ∑ j, |H.power j|)
  have hp1 (j) : p ≤ G.power j := by
    have h3 := Finset.single_le_sum (fun i _ => abs_nonneg (G.power i)) (Finset.mem_univ j)
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (H.power i)
    have := neg_abs_le (G.power j)
    simp only [p]
    omega
  have hp2 (j) : p ≤ H.power j := by
    have h3 := Finset.single_le_sum (fun i _ => abs_nonneg (H.power i)) (Finset.mem_univ j)
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (G.power i)
    have := neg_abs_le (H.power j)
    simp only [p]
    omega
  obtain ⟨R, hR, hGH⟩ := G.evalWithLog_eq_of_eventuallyEval H p b hGa
    (h1 _ (hmem hb (by simpa using hr))) hp1 hp2 he
  -- the terms with more logarithms cancel close to the end, for every value of the logarithm
  have h3 (s : ℝ) (hs : 0 < s) (hsR : s < R) (l : ℝ) :
      (H.truncateLog M).evalWithLog b s l = H.evalWithLog b s l := by
    have h4 := sum_mul_pow_eq_of_le hM (fun l => by
      simpa only [evalWithLog_eq_sum] using (hGH s hs hsR l).symm) l
    rw [H.evalWithLog_eq_sum, ← h4, evalWithLog_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [truncateLog]
    split_ifs <;> simp
  -- both sides are analytic in the ratio at a fixed value of the logarithm
  have h4 : Set.EqOn (fun s => H.evalWithLog b s (Real.log t))
      (fun s => (H.truncateLog M).evalWithLog b s (Real.log t)) (Set.Ioo 0 r) := by
    have h5 : 0 < min R r / 2 := by positivity
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := min R r / 2)
      (fun s hs => H.evalWithLog_analyticAt b hs.1 _ fun j => hH j s hs)
      (fun s hs => (H.truncateLog M).evalWithLog_analyticAt b hs.1 _ fun j => hH j s hs)
      isPreconnected_Ioo ⟨h5, by linarith [min_le_right R r]⟩ ?_
    filter_upwards [Ioo_mem_nhds h5 (show min R r / 2 < R by linarith [min_le_left R r])] with s hs
    exact (h3 s hs.1 hs.2 _).symm
  exact h4 ⟨ht0, ht⟩

end JointLaurentSection

/-- Near a direction at which `f` is a Laurent section, one bound holds for the number of
logarithms. -/
lemma IsSmoothLaurentSectionAt.eventually_hasLaurentLogBound {f : E × ℝ → ℂ} {a₀ : E} {N : ℤ}
    (hf : IsSmoothLaurentSectionAt f a₀ N) :
    ∃ M : ℕ, ∀ᶠ a in 𝓝 a₀, ∀ N', IsSmoothLaurentSectionAt f a N' → HasLaurentLogBound f a M := by
  obtain ⟨G, -, hG⟩ := isSmoothLaurentSectionAt_iff.1 hf
  refine ⟨G.extractLogDegree, ?_⟩
  have h1 : ∀ᶠ a in 𝓝 a₀, (∀ j, AnalyticAt ℝ (G.analytic j) (a, 0)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f (a, t) = G.eval a t := by
    refine (eventually_all.2 fun j => ?_).and ?_
    · exact (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually
        (G.analytic_at j).eventually_analyticAt
    · obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hG
      filter_upwards [ball_mem_nhds a₀ hδ] with a ha
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      refine h ⟨?_, ht.1⟩
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact max_lt ha ht.2
  filter_upwards [h1.eventually_nhds] with a ha N' hN
  obtain ⟨H, -, hH⟩ := isSmoothLaurentSectionAt_iff.1 hN
  refine HasLaurentLogBound.congr (H.hasLaurentLogBound ?_) hH
  have h2 : ∀ᶠ b in 𝓝 a, ∀ᶠ t in 𝓝[>] (0 : ℝ), f (b, t) = H.eval b t := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hH
    filter_upwards [ball_mem_nhds a hδ] with b hb
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    refine h ⟨?_, ht.1⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact max_lt hb ht.2
  filter_upwards [ha, h2] with b hb hb2
  exact ⟨⟨G.size, fun j _ => G.angular j b, fun j => contDiffAt_const, G.analytic,
    ha.self_of_nhds.1, G.power, G.logPower⟩, G.extract_log_bound, hb.1,
    (hb.2.and hb2).mono fun t h => h.1.symm.trans h.2⟩

/-- On a compact set of directions an admissible function has one bound for the number of
logarithms at the right end. -/
theorem IsPairAdmissibleRatio.exists_hasRightLogBound {V K : Set E} {T : ℝ} {f : E × ℝ → ℂ} {q : ℤ}
    (hf : IsPairAdmissibleRatio V T f q) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ M, HasRightLogBound K T f M := by
  have h1 : ∃ M, ∀ a ∈ K, ∀ N, IsSmoothLaurentSectionAt (fun p => f (p.1, T * (1 - p.2))) a N →
      HasLaurentLogBound (fun p => f (p.1, T * (1 - p.2))) a M := by
    refine hK.induction_on (p := fun S => ∃ M, ∀ a ∈ S, ∀ N,
      IsSmoothLaurentSectionAt (fun p => f (p.1, T * (1 - p.2))) a N →
        HasLaurentLogBound (fun p => f (p.1, T * (1 - p.2))) a M) ⟨0, by simp⟩
      (fun S S' h ⟨M, hM⟩ => ⟨M, fun a ha => hM a (h ha)⟩) ?_ fun a ha => ?_
    · rintro S S' ⟨M, hM⟩ ⟨M', hM'⟩
      refine ⟨max M M', fun a ha N hN => ?_⟩
      rcases ha with ha | ha
      exacts [(hM a ha N hN).mono (le_max_left _ _), (hM' a ha N hN).mono (le_max_right _ _)]
    · obtain ⟨N, hN⟩ := hf.2.2 a (hKV ha)
      obtain ⟨M, hM⟩ := hN.eventually_hasLaurentLogBound
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hM, M, fun b hb => hb⟩
  obtain ⟨M, hM⟩ := h1
  exact ⟨M, fun a ha => (hf.2.2 a (hKV ha)).elim fun N hN => hM a ha N hN⟩

/-- On a compact set of directions the admissible class and the bounded one are equal. -/
theorem IsPairAdmissiblePolynomial.bounded {V K : Set E} {T : ℝ} {f : E × ℝ → ℝ → ℂ} {q : ℤ}
    (hf : IsPairAdmissiblePolynomial V T f q) (hK : IsCompact K) (hKV : K ⊆ V) :
    IsPairBoundedAdmissiblePolynomial K T f q := by
  obtain ⟨n, g, hg, he⟩ := hf
  choose M hM using fun j => (hg j).exists_hasRightLogBound hK hKV
  refine ⟨n, ∑ j, M j, g, fun j => ⟨⟨fun a ha => (hg j).1 a (hKV ha), fun a ha =>
    (hg j).2.1 a (hKV ha), fun a ha => (hg j).2.2 a (hKV ha)⟩, fun a ha => (hM j a ha).mono ?_⟩,
    fun a ha => he a (hKV ha)⟩
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (M i)) (Finset.mem_univ j)

end MolecularGround
