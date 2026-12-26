module

public import MolecularGround.Analysis.PairPath
public import MolecularGround.Analysis.PairLogSeriesDerivative
public import MolecularGround.Analysis.PairPrimitiveEquation
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The series of the physical coefficient

If `u ^ κ • f` is the sum of a series with polynomials `c n` in the two logs, for small ratios and
for all values of the outer log, then the first two derivatives of `u ^ κ • f` along any direction
are the sums of the series of the derivatives. The radius does not depend on the log: all functions
are polynomials in the log of bounded degree, so finitely many values of the log are enough.
-/

open Filter Topology Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {m : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}
  {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {q : ℤ}
  {c : ℕ → Config m × Config 1 → PairLogPolynomial}

/-- The physical coefficient `u ^ κ • f` is the sum of the series with the coefficients `c` for
small ratios. The bounds and the radius may depend on the angles. -/
def HasPairExpansion (V : Set (Config m × Config 1)) (D d : ℝ)
    (f : (Config m × Config 1) × ℝ → ℝ → ℂ)
    (c : ℕ → Config m × Config 1 → PairLogPolynomial) : Prop :=
  (∃ K : ℕ, ∀ n, ∀ a ∈ V, (c n a).totalDegree ≤ K) ∧
  ∀ a ∈ V, PairGeometric (fun n => c n a) ∧ ∃ R > 0, ∀ t, 0 < t → t < R → ∀ τ,
    Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) • f (a, t) τ =
      pairCharacteristicSum D d τ (fun n => c n a) t

/-- The term of order `n` of the coefficient `pairPath D d f s l`, without the factor `s ^ n`. -/
def pairPathTerm (c : ℕ → Config m × Config 1 → PairLogPolynomial) (n : ℕ) (s l : ℝ)
    (b : Config m × Config 1) : ℂ :=
  ((‖b.2‖ / ‖b.1‖) ^ n : ℝ) •
    pairLogEval (l + Real.log s + Real.log ‖b.2‖) (l + Real.log ‖b.1‖) (c n b)

/-! ### Polynomials in the logs -/

/-- A polynomial of degree at most `K` is determined by its values at `0, …, K`. -/
lemma exists_polynomial_nodes (K : ℕ) : ∃ B : Fin (K + 1) → Polynomial ℂ,
    ∀ P : Polynomial ℂ, P.natDegree ≤ K →
      P = ∑ i : Fin (K + 1), Polynomial.C (P.eval ((i : ℕ) : ℂ)) * B i := by
  refine ⟨fun i => Lagrange.basis Finset.univ (fun i : Fin (K + 1) => ((i : ℕ) : ℂ)) i,
    fun P hP => ?_⟩
  have h1 : Set.InjOn (fun i : Fin (K + 1) => ((i : ℕ) : ℂ)) (Finset.univ : Finset (Fin (K + 1))) :=
    fun i _ j _ h => Fin.ext (by simpa using h)
  have h2 := Lagrange.eq_interpolate (f := P) h1 (by
    simpa using (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)))
  rw [Lagrange.interpolate_apply] at h2
  exact h2

/-- On a line in the two logs a polynomial is a polynomial in one variable. -/
lemma exists_polynomial_pairLogEval (p : PairLogPolynomial) (e₀ e₁ α β : ℝ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ p.totalDegree ∧
      ∀ x : ℝ, P.eval (x : ℂ) = pairLogEval (e₀ * x + α) (e₁ * x + β) p := by
  refine ⟨MvPolynomial.aeval ![Polynomial.C (e₀ : ℂ) * Polynomial.X + Polynomial.C (α : ℂ),
    Polynomial.C (e₁ : ℂ) * Polynomial.X + Polynomial.C (β : ℂ)] p, ?_, fun x => ?_⟩
  · have h := MvPolynomial.aeval_natDegree_le p le_rfl ![Polynomial.C (e₀ : ℂ) * Polynomial.X +
      Polynomial.C (α : ℂ), Polynomial.C (e₁ : ℂ) * Polynomial.X + Polynomial.C (β : ℂ)] (n := 1)
      (Fin.forall_fin_two.2 ⟨Polynomial.natDegree_linear_le, Polynomial.natDegree_linear_le⟩)
    rwa [mul_one] at h
  · rw [← Polynomial.coe_evalRingHom, MvPolynomial.map_aeval, pairLogEval, MvPolynomial.eval]
    congr 2
    · ext z
      simp
    · funext i
      fin_cases i <;> simp

/-! ### The series in the powers of `log s` -/

/-- For fixed `l` the coefficient has a series in the sense of `HasLogSeries`, with the terms
`pairPathTerm`. -/
lemma HasPairExpansion.exists_logSeries (hc : HasPairExpansion V D d f c)
    (hV' : V ⊆ pairNonparallel m) :
    ∃ K : ℕ, (∀ n, ∀ a ∈ V, (c n a).totalDegree ≤ K) ∧ ∀ l : ℝ,
      ∃ b : ℕ → ℕ → Config m × Config 1 → ℂ,
        HasLogSeries V (fun p => pairPath D d f p.2 l p.1) K b ∧ ∀ n s, ∀ a ∈ V,
          ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • b n k a = pairPathTerm c n s l a := by
  obtain ⟨⟨K, hK⟩, hc⟩ := hc
  refine ⟨K, hK, fun l => ?_⟩
  obtain ⟨B, hB⟩ := exists_polynomial_nodes K
  choose P hP hPe using fun (n : ℕ) (a : Config m × Config 1) =>
    exists_polynomial_pairLogEval (c n a) 1 0 (l + Real.log ‖a.2‖) (l + Real.log ‖a.1‖)
  have h1 (n : ℕ) (s : ℝ) (a : Config m × Config 1) (ha : a ∈ V) :
      ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • (((‖a.2‖ / ‖a.1‖) ^ n : ℝ) • (P n a).coeff k) =
        pairPathTerm c n s l a := by
    have h2 := hPe n a (Real.log s)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((hP n a).trans (hK n a ha)))] at h2
    rw [pairPathTerm, show l + Real.log s + Real.log ‖a.2‖ =
        1 * Real.log s + (l + Real.log ‖a.2‖) by
      ring, show l + Real.log ‖a.1‖ = 0 * Real.log s + (l + Real.log ‖a.1‖) by ring, ← h2,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨fun n k a => ((‖a.2‖ / ‖a.1‖) ^ n : ℝ) • (P n a).coeff k, fun a ha => ⟨fun n k hk => ?_,
    ?_, ?_⟩, h1⟩
  · beta_reduce
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (((hP n a).trans (hK n a ha)).trans_lt hk),
      smul_zero]
  · obtain ⟨A, hA, B₀, hB₀, hg⟩ := (hc a ha).1
    let M : ℝ := 1 + K + |l + Real.log ‖a.2‖| + |l + Real.log ‖a.1‖|
    let L : ℝ := ((K + 1 : ℕ) : ℝ) ^ 2 * M ^ (2 * K)
    let S : ℝ := ∑ i, ∑ k ∈ Finset.range (K + 1), ‖(B i).coeff k‖
    have hM : 0 ≤ M := by positivity
    have hS : 0 ≤ S := by positivity
    refine ⟨L * A * S, by positivity, ‖a.2‖ / ‖a.1‖ * B₀, mul_pos (div_pos
      (norm_pos_iff.2 (hV' ha).2.1) (norm_pos_iff.2 (hV' ha).1)) hB₀, fun n k => ?_⟩
    have h2 : ‖(P n a).coeff k‖ ≤ L * A * S * B₀ ^ n := by
      rcases lt_or_ge K k with hk | hk
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (((hP n a).trans (hK n a ha)).trans_lt hk),
          norm_zero]
        positivity
      have h3 (i : Fin (K + 1)) : ‖(P n a).eval ((i : ℕ) : ℂ)‖ ≤ L * (A * B₀ ^ n) := by
        have h4 := hPe n a (i : ℕ)
        rw [Complex.ofReal_natCast] at h4
        have h5 : ((i : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 i.2
        have h6 := abs_nonneg (l + Real.log ‖a.2‖)
        have h7 := abs_nonneg (l + Real.log ‖a.1‖)
        rw [h4]
        refine (pairLogEval_norm_le_grid _ (hK n a ha) (M := M) ?_ ?_ ?_).trans
          (mul_le_mul_of_nonneg_left (hg n) (by positivity))
        · have : (0 : ℝ) ≤ K := by positivity
          linarith
        · refine (abs_add_le _ _).trans ?_
          rw [one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℕ))]
          linarith
        · rw [zero_mul, zero_add]
          have : (0 : ℝ) ≤ K := by positivity
          linarith
      rw [hB _ ((hP n a).trans (hK n a ha)), Polynomial.finsetSum_coeff]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ i, L * (A * B₀ ^ n) * ∑ k ∈ Finset.range (K + 1), ‖(B i).coeff k‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Polynomial.coeff_C_mul, norm_mul]
            exact mul_le_mul (h3 i) (Finset.single_le_sum (f := fun k => ‖(B i).coeff k‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
              (norm_nonneg _) (by positivity)
        _ = _ := by rw [← Finset.mul_sum]; ring
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    calc _ ≤ (‖a.2‖ / ‖a.1‖) ^ n * (L * A * S * B₀ ^ n) := by gcongr
      _ = _ := by ring
  · obtain ⟨A, hA, B₀, hB₀, hg⟩ := (hc a ha).1
    obtain ⟨R, hR, h2⟩ := (hc a ha).2
    have hx : 0 < ‖a.1‖ := norm_pos_iff.2 (hV' ha).1
    have hu : 0 < ‖a.2‖ := norm_pos_iff.2 (hV' ha).2.1
    have hρ : 0 < ‖a.2‖ / ‖a.1‖ := div_pos hu hx
    refine ⟨min R B₀⁻¹ / (‖a.2‖ / ‖a.1‖), by positivity, fun s hs hs' => ?_⟩
    rw [lt_div_iff₀ hρ, lt_min_iff] at hs'
    have hr := mul_pos hs hρ
    have h3 := h2 _ hr hs'.1 (l + Real.log ‖a.1‖ +
      Real.log (1 - D * (s * (‖a.2‖ / ‖a.1‖)) / d))
    simp only [h1 _ s a ha]
    change HasSum _ (Real.exp (pairPhaseResidue D d a *
      Real.log (1 - D * (s * (‖a.2‖ / ‖a.1‖)) / d)) • f (a, s * (‖a.2‖ / ‖a.1‖)) _)
    rw [h3]
    have h4 := (pairCharacteristicTerm_summable D d (l + Real.log ‖a.1‖ +
      Real.log (1 - D * (s * (‖a.2‖ / ‖a.1‖)) / d)) _ (hK · a ha) hA.le hB₀ hr
        ((mul_comm _ _).trans_lt ((lt_inv_mul_iff₀' hB₀).1 (by simpa using hs'.2))) hg).hasSum
    refine (congrArg (HasSum · _) (funext fun n => ?_)).mpr h4
    have h5 : Real.log (s * (‖a.2‖ / ‖a.1‖)) =
        Real.log s + Real.log ‖a.2‖ - Real.log ‖a.1‖ := by
      rw [Real.log_mul hs.ne' hρ.ne', Real.log_div hu.ne' hx.ne', add_sub_assoc]
    rw [pairCharacteristicTerm, pairPathTerm, pairCharacteristicInnerLog,
      pairCharacteristicOuterLog, h5, add_sub_cancel_right,
      show l + Real.log ‖a.1‖ + (Real.log s + Real.log ‖a.2‖ - Real.log ‖a.1‖) =
        l + Real.log s + Real.log ‖a.2‖ by ring, smul_smul, ← mul_pow, Complex.real_smul]
    push_cast
    rfl

/-! ### Derivatives of the terms and of the sum -/

/-- The value of a polynomial of degree at most `J` at `l` is a fixed combination of its values at
`0, …, J`. -/
lemma exists_nodes (J : ℕ) : ∃ z : ℝ → Fin (J + 1) → ℂ, ∀ F : ℝ → ℂ,
    (∃ P : Polynomial ℂ, P.natDegree ≤ J ∧ ∀ x : ℝ, F x = P.eval (x : ℂ)) →
      ∀ l, F l = ∑ i, z l i * F ((i : ℕ) : ℝ) := by
  obtain ⟨B, hB⟩ := exists_polynomial_nodes J
  refine ⟨fun l i => (B i).eval (l : ℂ), fun F ⟨P, hP, hF⟩ l => ?_⟩
  rw [hF, hB P hP, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, hF, Complex.ofReal_natCast]

/-- As a function of `l` the coefficient is a polynomial of bounded degree. -/
lemma IsPairAdmissiblePolynomial.exists_polynomial_pairPath
    (hf : IsPairAdmissiblePolynomial V (d / D) f q) : ∃ K : ℕ, ∀ s, ∀ b ∈ V,
      s * (‖b.2‖ / ‖b.1‖) ∈ Ioo 0 (d / D) → ∃ P : Polynomial ℂ, P.natDegree ≤ K ∧
        ∀ l : ℝ, pairPath D d f s l b = P.eval (l : ℂ) := by
  obtain ⟨K, g, -, he⟩ := hf
  refine ⟨K, fun s b hb hs => ?_⟩
  let r := s * (‖b.2‖ / ‖b.1‖)
  let e := Real.exp (pairPhaseResidue D d b * Real.log (1 - D * r / d))
  let x := Real.log ‖b.1‖ + Real.log (1 - D * r / d)
  refine ⟨∑ j : Fin (K + 1), Polynomial.C (e * g j (b, r)) *
    (Polynomial.X + Polynomial.C (x : ℂ)) ^ (j : ℕ), ?_, fun l => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact Nat.lt_succ_iff.1 j.2
  · simp only [pairPath]
    rw [he b hb _ hs, Finset.smul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Complex.real_smul, e, x, r]
    push_cast
    ring

/-- As a function of `l` a term is a polynomial of bounded degree. -/
lemma exists_polynomial_pairPathTerm {K : ℕ} {n : ℕ} {b : Config m × Config 1}
    (hK : (c n b).totalDegree ≤ K) (s : ℝ) : ∃ P : Polynomial ℂ, P.natDegree ≤ K ∧
      ∀ l : ℝ, pairPathTerm c n s l b = P.eval (l : ℂ) := by
  obtain ⟨P, hP, h⟩ := exists_polynomial_pairLogEval (c n b) 1 1 (Real.log s + Real.log ‖b.2‖)
    (Real.log ‖b.1‖)
  refine ⟨Polynomial.C (((‖b.2‖ / ‖b.1‖) ^ n : ℝ) : ℂ) * P,
    (Polynomial.natDegree_C_mul_le _ _).trans (hP.trans hK), fun l => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, h, one_mul, ← add_assoc, pairPathTerm,
    Complex.real_smul]

/-- The value and the first two derivatives of the coefficient are the sums of the series of the
values and derivatives of the terms. The radius does not depend on the log. -/
theorem HasPairExpansion.exists_hasSum_fderiv (hc : HasPairExpansion V D d f c)
    (hf : IsPairAdmissiblePolynomial V (d / D) f q) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) :
    (∀ n s l, ∀ a ∈ V, ContDiffAt ℝ ∞ (pairPathTerm c n s l) a) ∧
    ∀ a ∈ V, ∀ {ι : Type} [Finite ι] (v : ι → Config m × Config 1), ∃ R > 0, ∀ s, 0 < s → s < R →
      ∀ l, HasSum (fun n => s ^ n • pairPathTerm c n s l a) (pairPath D d f s l a) ∧ ∀ e,
        HasSum (fun n => s ^ n • fderiv ℝ (pairPathTerm c n s l) a (v e))
          (fderiv ℝ (pairPath D d f s l) a (v e)) ∧
        HasSum (fun n => s ^ n •
            fderiv ℝ (fun b => fderiv ℝ (pairPathTerm c n s l) b (v e)) a (v e))
          (fderiv ℝ (fun b => fderiv ℝ (pairPath D d f s l) b (v e)) a (v e)) := by
  obtain ⟨K, hK, hs⟩ := hc.exists_logSeries hV'
  obtain ⟨K', hK'⟩ := hf.exists_polynomial_pairPath
  obtain ⟨z, hz⟩ := exists_nodes (max K K')
  have hsec (l : ℝ) (a : Config m × Config 1) (ha : a ∈ V) := hf.pairPath_section hV hV' hD hd l ha
  have hsm (n : ℕ) (s l : ℝ) (a : Config m × Config 1) (ha : a ∈ V) :
      ContDiffAt ℝ ∞ (pairPathTerm c n s l) a := by
    obtain ⟨b, hb, he⟩ := hs l
    have h1 := (hb.fderiv_apply hV (hsec l)).1 a ha n
    have h2 : ContDiffAt ℝ ∞ (fun a => ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • b n k a) a :=
      .sum fun k _ => (h1 k).const_smul (Real.log s ^ k)
    exact h2.congr_of_eventuallyEq
      (Filter.mem_of_superset (hV.mem_nhds ha) fun c hc => (he n s c hc).symm)
  refine ⟨hsm, fun a ha ι _ v => ?_⟩
  let S (s l : ℝ) (u : Config m × Config 1) : Prop :=
    HasSum (fun n => s ^ n • pairPathTerm c n s l a) (pairPath D d f s l a) ∧
      HasSum (fun n => s ^ n • fderiv ℝ (pairPathTerm c n s l) a u)
        (fderiv ℝ (pairPath D d f s l) a u) ∧
      HasSum (fun n => s ^ n • fderiv ℝ (fun b => fderiv ℝ (pairPathTerm c n s l) b u) a u)
        (fderiv ℝ (fun b => fderiv ℝ (pairPath D d f s l) b u) a u)
  -- one value of the log
  have h1 (l : ℝ) (u : Config m × Config 1) : ∀ᶠ s in 𝓝[>] 0, S s l u := by
    obtain ⟨b, hb, he⟩ := hs l
    have h2 (n : ℕ) (s : ℝ) : (fun a => ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • b n k a)
        =ᶠ[𝓝 a] pairPathTerm c n s l :=
      Filter.mem_of_superset (hV.mem_nhds ha) fun c hc => he n s c hc
    have h3 (n : ℕ) (s : ℝ) : (fun a => fderiv ℝ (fun a => ∑ k ∈ Finset.range (K + 1),
        Real.log s ^ k • b n k a) a u) =ᶠ[𝓝 a]
          fun a => fderiv ℝ (pairPathTerm c n s l) a u :=
      (h2 n s).eventually_nhds.mono fun x hx =>
        congrArg (fun A : Config m × Config 1 →L[ℝ] ℂ => A u) (EventuallyEq.fderiv_eq hx)
    filter_upwards [hb.eventually_hasSum hV (hsec l) ha u] with s h4
    simpa only [S, (h2 _ s).eq_of_nhds, (h3 _ s).eq_of_nhds, (h3 _ s).fderiv_eq] using h4
  have hρ : ContinuousAt (fun b : Config m × Config 1 => ‖b.2‖ / ‖b.1‖) a :=
    continuous_snd.norm.continuousAt.div continuous_fst.norm.continuousAt
      (norm_ne_zero_iff.2 (hV' ha).1)
  have hρ0 : 0 < ‖a.2‖ / ‖a.1‖ := div_pos (norm_pos_iff.2 (hV' ha).2.1) (norm_pos_iff.2 (hV' ha).1)
  have h2 : ∀ᶠ s in 𝓝[>] 0, (∀ (i : Fin (max K K' + 1)) (e : Option ι),
      S s ((i : ℕ) : ℝ) (e.elim 0 v)) ∧
      s * (‖a.2‖ / ‖a.1‖) ∈ Ioo 0 (d / D) := by
    refine (eventually_all.2 fun i => eventually_all.2 fun e => h1 _ _).and ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos (div_pos hd hD) hρ0)] with s hs
    exact ⟨mul_pos hs.1 hρ0, (lt_div_iff₀ hρ0).1 hs.2⟩
  obtain ⟨R, hR, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨R, hR, fun s hs0 hsR l => ?_⟩
  obtain ⟨h4, h5⟩ := h3 ⟨hs0, hsR⟩
  suffices h6 : ∀ u, (∀ i : Fin (max K K' + 1), S s ((i : ℕ) : ℝ) u) → S s l u from
    ⟨(h6 0 fun i => h4 i none).1, fun e => (h6 (v e) fun i => h4 i (some e)).2⟩
  intro u h4
  have h6 : pairPath D d f s l =ᶠ[𝓝 a] fun b =>
      ∑ i, z l i * pairPath D d f s ((i : ℕ) : ℝ) b := by
    filter_upwards [hV.mem_nhds ha, (continuousAt_const.mul hρ).eventually
      (isOpen_Ioo.mem_nhds h5)] with b hb hb'
    obtain ⟨P, hP, h⟩ := hK' s b hb hb'
    exact hz _ ⟨P, hP.trans (le_max_right _ _), h⟩ l
  have h7 (n : ℕ) : pairPathTerm c n s l =ᶠ[𝓝 a] fun b =>
      ∑ i, z l i * pairPathTerm c n s ((i : ℕ) : ℝ) b := by
    filter_upwards [hV.mem_nhds ha] with b hb
    exact hz _ (exists_polynomial_pairPathTerm ((hK n b hb).trans (le_max_left _ _)) s) l
  have h8 := fderiv_linear_combination h6
    (fun i => (hf.fderiv_pairPath hV hV' hD hd ha h5).1) u
  have h9 (n : ℕ) := fderiv_linear_combination (h7 n) (fun i => hsm n s _ a ha) u
  have key {x : ℕ → Fin (max K K' + 1) → ℂ} {y : Fin (max K K' + 1) → ℂ}
      (h : ∀ i, HasSum (fun n => s ^ n • x n i) (y i)) :
      HasSum (fun n => s ^ n • ∑ i, z l i * x n i) (∑ i, z l i * y i) := by
    simp only [Finset.smul_sum, ← mul_smul_comm]
    exact hasSum_sum fun i _ => (h i).mul_left _
  simp only [S, h8, h9]
  exact ⟨key fun i => (h4 i).1, key fun i => (h4 i).2.1, key fun i => (h4 i).2.2⟩

end MolecularGround
