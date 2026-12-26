module
public import MolecularGround.Analysis.LogLimit

/-!
# Finite expansions in the logarithm with smooth coefficients

Near `(a, 0)` a function `g (b, t)` of a parameter `b` and of `t > 0` can be a finite sum of powers
of `log t` with coefficients that are smooth in `(b, t)`. Then `g (b, ·)` is close to a polynomial
in `log t`, whose coefficients are smooth in `b`. Derivatives in `b` and in `log t` act on this
polynomial.
-/

open Filter Topology Polynomial Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
  {h : Fin (K + 1) → E × ℝ → ℂ} {g : E × ℝ → ℂ} {a : E}

/-- Near `(a, 0)` the function `g` is the sum of the terms `log t ^ j • h j (b, t)`. -/
structure HasLogSection (h : Fin (K + 1) → E × ℝ → ℂ) (g : E × ℝ → ℂ) (a : E) : Prop where
  smooth : ∀ j, ContDiffAt ℝ ∞ (h j) (a, 0)
  eq : ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a, 0), g p =
    ∑ j : Fin (K + 1), (Real.log p.2 ^ (j : ℕ) : ℝ) • h j p

/-- The polynomial in `log t` at the parameter `b`. -/
def logSectionPoly (h : Fin (K + 1) → E × ℝ → ℂ) (b : E) : ℂ[X] :=
  ∑ j : Fin (K + 1), X ^ (j : ℕ) * C (h j (b, 0))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma logSectionPoly_eval (h : Fin (K + 1) → E × ℝ → ℂ) (b : E) (L : ℝ) :
    (logSectionPoly h b).eval (L : ℂ) = ∑ j : Fin (K + 1), (L ^ (j : ℕ) : ℝ) • h j (b, 0) := by
  simp only [logSectionPoly, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, Complex.real_smul,
    Complex.ofReal_pow]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma logSectionPoly_natDegree_le (h : Fin (K + 1) → E × ℝ → ℂ) (b : E) :
    (logSectionPoly h b).natDegree ≤ K :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_mul_C_le _ _).trans
    ((natDegree_X_pow_le _).trans (by omega))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma logSectionPoly_coeff (h : Fin (K + 1) → E × ℝ → ℂ) (b : E) (p : ℕ) :
    (logSectionPoly h b).coeff p = ∑ j : Fin (K + 1), if p = j then h j (b, 0) else 0 := by
  simp [logSectionPoly, coeff_X_pow]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma setOf_snd_pos : {p : E × ℝ | 0 < p.2} = univ ×ˢ Ioi 0 := by ext; simp

namespace HasLogSection

/-- The logarithms in a Laurent section without negative powers. -/
lemma of_laurent (hg : IsSmoothLaurentSectionAt g a 0) :
    ∃ (K : ℕ) (h : Fin (K + 1) → E × ℝ → ℂ), HasLogSection h g a := by
  obtain ⟨G, hG, he⟩ := isSmoothLaurentSectionAt_iff.1 hg
  let K := Finset.univ.sup G.logPower
  refine ⟨K, fun j p => ∑ i, if G.logPower i = j then
    (G.angular i p.1 * p.2 ^ (G.power i).toNat) • G.analytic i p else 0, fun j => ?_, ?_⟩
  · refine .sum fun i _ => ?_
    split_ifs
    · exact (((G.angular_smooth i).comp (a, 0) contDiffAt_fst).mul (contDiffAt_snd.pow _)).smul
        (G.analytic_at i).contDiffAt
    · exact contDiffAt_const
  · filter_upwards [he] with p hp
    simp only [hp, JointLaurentSection.eval, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : G.logPower i < K + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := G.logPower) (Finset.mem_univ i))
    rw [Finset.sum_eq_single (⟨G.logPower i, h1⟩ : Fin (K + 1)) (fun j _ hj => ?_) (by simp)]
    · rw [ite_eq_left rfl, smul_smul, ← zpow_natCast p.2, Int.toNat_of_nonneg (hG i)]
      congr 1
      ring
    · rw [ite_eq_right fun h => hj (Fin.ext h.symm), smul_zero]

lemma eventually_nhds (hg : HasLogSection h g a) : ∀ᶠ b in 𝓝 a, (∀ j, ContDiffAt ℝ 1 (h j) (b, 0)) ∧
    ∀ᶠ t in 𝓝[>] 0, g (b, t) = ∑ j : Fin (K + 1), (Real.log t ^ (j : ℕ) : ℝ) • h j (b, t) := by
  have h1 := hg.eq
  rw [setOf_snd_pos, nhdsWithin_prod_eq, nhdsWithin_univ] at h1
  refine Filter.Eventually.and (eventually_all.2 fun j => ?_) h1.curry
  exact (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually
    (((hg.smooth j).of_le (m := 1) (by simp)).eventually (by simp))

lemma hasLogLimit (hg : HasLogSection h g a) :
    ∀ᶠ b in 𝓝 a, HasLogLimit (fun t => g (b, t)) (logSectionPoly h b) := by
  filter_upwards [hg.eventually_nhds] with b hb
  have h1 (j : Fin (K + 1)) : DifferentiableAt ℝ (fun t => h j (b, t)) 0 :=
    ((hb.1 j).differentiableAt (by simp)).comp (0 : ℝ)
      ((differentiableAt_const b).prodMk differentiableAt_id)
  refine (HasLogLimit.sum (s := Finset.univ) fun (j : Fin (K + 1)) _ => (HasLogLimit.log.pow
    (j : ℕ)).mul (.of_differentiableAt (h1 j))).congr (hb.2.mono fun t ht => ?_)
  simp only [ht, Complex.real_smul, Complex.ofReal_pow]

/-- The derivative in the parameter. -/
lemma fderiv_fst (hg : HasLogSection h g a) (v : E) :
    HasLogSection (fun j p => fderiv ℝ (h j) p (v, 0))
      (fun p => fderiv ℝ (fun b => g (b, p.2)) p.1 v) a where
  smooth j := ((hg.smooth j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  eq := by
    have h1 : ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a, 0), ∀ j, DifferentiableAt ℝ (h j) p :=
      nhdsWithin_le_nhds (eventually_all.2 fun j => (((hg.smooth j).of_le (m := 1)
        (by simp)).eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp))
    filter_upwards [h1, eventually_eventually_nhdsWithin.2 hg.eq, self_mem_nhdsWithin]
      with p hp hp' hp0
    rw [(isOpen_lt continuous_const continuous_snd).nhdsWithin_eq hp0] at hp'
    have h2 : (fun b => g (b, p.2)) =ᶠ[𝓝 p.1] fun b =>
        ∑ j : Fin (K + 1), (Real.log p.2 ^ (j : ℕ) : ℝ) • h j (b, p.2) :=
      (Continuous.prodMk_left p.2).continuousAt.eventually hp'
    have h3 (j : Fin (K + 1)) := ((hp j).hasFDerivAt.comp (f := fun b => (b, p.2)) p.1
      (hasFDerivAt_prodMk_left p.1 p.2)).fun_const_smul (Real.log p.2 ^ (j : ℕ))
    rw [h2.fderiv_eq]
    refine (congrArg (· v) (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => h3 j).fderiv).trans ?_
    simp only [sum_apply]
    rfl

/-- The derivative in the parameter acts on the polynomial. -/
lemma eval_fderiv_fst (hg : HasLogSection h g a) (v : E) (L : ℝ) : ∀ᶠ b in 𝓝 a,
    fderiv ℝ (fun b => (logSectionPoly h b).eval (L : ℂ)) b v =
      (logSectionPoly (fun j p => fderiv ℝ (h j) p (v, 0)) b).eval (L : ℂ) := by
  filter_upwards [hg.eventually_nhds] with b hb
  simp only [logSectionPoly_eval]
  have h3 (j : Fin (K + 1)) := (((hb.1 j).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun b => (b, (0 : ℝ))) b (hasFDerivAt_prodMk_left b 0)).fun_const_smul (L ^ (j : ℕ))
  refine (congrArg (· v) (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => h3 j).fderiv).trans ?_
  simp only [sum_apply]
  rfl

lemma contDiffAt_eval (hg : HasLogSection h g a) {L : E → ℝ} (hL : ContDiffAt ℝ ∞ L a) :
    ContDiffAt ℝ ∞ (fun b => (logSectionPoly h b).eval (L b : ℂ)) a := by
  simp only [logSectionPoly_eval]
  exact .sum fun j _ => (hL.pow _).smul
    ((hg.smooth j).comp a (contDiffAt_id.prodMk contDiffAt_const))

lemma contDiffAt_coeff (hg : HasLogSection h g a) (p : ℕ) :
    ContDiffAt ℝ ∞ (fun b => (logSectionPoly h b).coeff p) a := by
  simp only [logSectionPoly_coeff]
  refine .sum fun j _ => ?_
  split_ifs
  · exact (hg.smooth j).comp a (contDiffAt_id.prodMk contDiffAt_const)
  · exact contDiffAt_const

/-- The derivative in `log t` acts on the polynomial. -/
lemma hasLogLimit_deriv (hg : HasLogSection h g a) : HasLogLimit
    (fun t => (t : ℂ) * deriv (fun s => g (a, s)) t) (derivative (logSectionPoly h a)) := by
  have h0 (j) : ContDiffAt ℝ ∞ (fun t => h j (a, t)) 0 :=
    (hg.smooth j).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, DifferentiableAt ℝ (fun t => h j (a, t)) t :=
    nhdsWithin_le_nhds (eventually_all.2 fun j => (((h0 j).of_le (m := 1)
      (by simp)).eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp))
  have h2 (j : Fin (K + 1)) : HasLogLimit (fun t => (Real.log t : ℂ) ^ ((j : ℕ) - 1) *
      (((j : ℕ) : ℂ) * h j (a, t)) + (t : ℂ) * deriv (fun t => h j (a, t)) t *
        (X ^ (j : ℕ) : ℂ[X]).eval (Real.log t : ℂ))
      (X ^ ((j : ℕ) - 1) * (C ((j : ℕ) : ℂ) * C (h j (a, 0))) + 0) := by
    have h3 : ContinuousAt (deriv fun t => h j (a, t)) 0 := by
      have h4 := ((h0 j).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))
      exact h4
    exact ((HasLogLimit.log.pow _).mul ((HasLogLimit.of_differentiableAt
      ((h0 j).differentiableAt (by simp))).const_mul _)).add (.of_small
        ((IsLogSmall.of_mul_tendsto (h3.tendsto.mono_left nhdsWithin_le_nhds)).mul_eval _))
  have h3 := (HasLogLimit.sum (s := Finset.univ) fun j _ => h2 j)
  have h4 : derivative (logSectionPoly h a) = ∑ j : Fin (K + 1),
      (X ^ ((j : ℕ) - 1) * (C ((j : ℕ) : ℂ) * C (h j (a, 0))) + 0) := by
    simp only [logSectionPoly, derivative_sum, derivative_mul, derivative_X_pow, derivative_C,
      mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  refine h3.congr ?_
  have h5 := hg.eventually_nhds.self_of_nhds.2
  filter_upwards [h1, eventually_eventually_nhdsWithin.2 h5, self_mem_nhdsWithin] with t ht ht' ht0
  rw [isOpen_Ioi.nhdsWithin_eq ht0] at ht'
  have ht1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht0)
  have h6 (j : Fin (K + 1)) : HasDerivAt (fun t => (Real.log t ^ (j : ℕ) : ℝ) • h j (a, t)) _ t :=
    ((Real.hasDerivAt_log (ne_of_gt ht0)).pow (j : ℕ)).smul (ht j).hasDerivAt
  rw [EventuallyEq.deriv_eq ht', (HasDerivAt.fun_sum fun j _ => h6 j).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.real_smul, eval_pow, eval_X, Pi.pow_apply]
  push_cast
  field_simp
  ring

end HasLogSection

end MolecularGround
