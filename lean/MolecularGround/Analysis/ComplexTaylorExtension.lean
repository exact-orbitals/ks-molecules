module
public import MolecularGround.Analysis.ComplexTaylorSeries
open Metric Filter Topology
open scoped ENNReal NNReal ContDiff BigOperators
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma iteratedDeriv_line {f : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ ι) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun t : ℝ => f (t • x)) t =
      iteratedFDeriv ℝ n f (t • x) (fun _ => x) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n (f ∘ L) t (fun _ => 1) = _
  rw [L.iteratedFDeriv_comp_right hf t (by simp)]
  simp [L]

lemma real_iteratedFDeriv_diagonal_bound {f : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    {y : EuclideanSpace ℝ ι}
    (hw : ∀ w : List ι, ‖partialWord w f y‖ ≤ M*D^w.length*(w.length.factorial:ℝ))
    (n : ℕ) (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ n f y (fun _ => x)‖ ≤
      M*((Fintype.card ι:ℝ)*D*‖x‖)^n*(n.factorial:ℝ) := by
  let A := iteratedFDeriv ℝ n f y
  have h := complexMultilinearLift_norm_le (A:=A)
    (show 0 ≤ M*D^n*(n.factorial:ℝ) by positivity)
    (fun p => by dsimp [A]; rw [basis_iteratedFDeriv_word hf]; simpa using hw (List.ofFn p))
  have h1 := (complexMultilinearLift A).le_opNorm (fun _ => realEmbed x)
  rw [complexMultilinearLift_real] at h1
  have h2 : ‖A (fun _ => x)‖ ≤ ‖complexMultilinearLift A‖*‖x‖^n := by
    simpa only [LinearIsometry.norm_map,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h1
  exact h2.trans ((mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)).trans_eq (by
    rw [mul_pow,mul_pow]; ring))

lemma taylorWithinEval_zero_one_sum {f : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ ι) (n : ℕ) :
    taylorWithinEval (fun t : ℝ => f (t • x)) n (Set.Icc 0 1) 0 1 =
      ∑ j ∈ Finset.range (n+1), complexTaylorSeries f j (fun _ => realEmbed x) := by
  let g := fun t : ℝ => f (t • x)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.smul contDiff_const)
  have hder (j : ℕ) : iteratedDerivWithin j g (Set.Icc 0 1) 0 =
      iteratedFDeriv ℝ j f 0 (fun _ => x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1))
      (hg.contDiffAt.of_le (by simp)) (by norm_num),iteratedDeriv_line hf]
    simp
  induction n with
  | zero =>
    simp [taylorWithinEval,taylorWithin,taylorCoeffWithin,complexTaylorSeries_real,g,iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [taylorWithinEval_succ,Finset.sum_range_succ,ih,complexTaylorSeries_real]
    change _ + _ • iteratedDerivWithin (n+1) g (Set.Icc 0 1) 0 = _
    rw [hder (n+1),Nat.factorial_succ]
    simp [Nat.cast_mul,Nat.cast_add,mul_comm]

/-- Real agreement of the lifted complex Taylor series, by a quantitative real Taylor remainder. -/
lemma complexTaylorSeries_agrees {f : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hword : ∀ y ∈ ball (0:EuclideanSpace ℝ ι) (1/8), ∀ w : List ι,
      ‖partialWord w f y‖ ≤ M*D^w.length*(w.length.factorial:ℝ))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ ball 0 (1/8))
    (hsmall : (Fintype.card ι:ℝ)*D*‖x‖ < 1)
    (hsum : Summable fun n => complexTaylorSeries f n (fun _ => realEmbed x)) :
    (complexTaylorSeries f).sum (realEmbed x) = f x := by
  let g := fun t : ℝ => f (t • x)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.smul contDiff_const)
  let Q := (Fintype.card ι:ℝ)*D*‖x‖
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ1 : Q < 1 := hsmall
  have hseg (t : ℝ) (ht : t ∈ Set.Icc 0 1) : t • x ∈ ball 0 (1/8) := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [mem_ball,dist_zero_right] using hx)
  have hder (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      ‖iteratedDerivWithin n g (Set.Icc 0 1) t‖ ≤ M*Q^n*(n.factorial:ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1))
      (hg.contDiffAt.of_le (by simp)) ht,iteratedDeriv_line hf]
    exact real_iteratedFDeriv_diagonal_bound hf hM hD (hword _ (hseg t ht)) n x
  have hrem (n : ℕ) :
      ‖(∑ j ∈ Finset.range (n+1), complexTaylorSeries f j (fun _ => realEmbed x))-f x‖ ≤
        M*((n+1:ℕ):ℝ)*Q^(n+1) := by
    rw [← taylorWithinEval_zero_one_sum hf,norm_sub_rev]
    have h := taylor_mean_remainder_bound
      (hf:=hg.contDiffOn.of_le (by simp))
      (hx:=(by norm_num : (1:ℝ) ∈ Set.Icc 0 1))
      (hC:=fun t ht => hder (n+1) t ht)
    rw [← show g 1=f x by simp [g]]
    change ‖g 1-taylorWithinEval g n (Set.Icc 0 1) 0 1‖ ≤ _
    apply h.trans_eq
    rw [sub_zero,one_pow,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
    have hp : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have hlim : Tendsto (fun n : ℕ => M*((n+1:ℕ):ℝ)*Q^(n+1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hQ hQ1).comp (tendsto_add_atTop_nat 1)
    simpa [mul_assoc] using (tendsto_const_nhds (x:=M)).mul h
  have hlim2 : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range (n+1), complexTaylorSeries f j (fun _ => realEmbed x)) atTop (𝓝 (f x)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hrem) hlim)
  have hlim3 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim3 hlim2

end MolecularGround
