module
public import MolecularGround.Analysis.PairCharacteristicGerm
public import MolecularGround.Analysis.PairCharacteristicConvergence
public import MolecularGround.Analysis.PairLeadingNoInner
public import MolecularGround.Analysis.PairPhysicalPhase
open MvPolynomial Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

lemma pairLogCoeff_inner_zero (p : PairLogPolynomial) (h : pderiv 0 p=0)
    {a b : ℕ} (ha : 0<a) : p.coeff (pairLogMonomial a b)=0 := by
  have h' := congrArg (fun q : PairLogPolynomial=>q.coeff (pairLogMonomial (a-1) b)) h
  rw [coeff_pderiv] at h'
  change _=0 at h'
  have he : pairLogMonomial (a-1) b+Finsupp.single 0 1 = pairLogMonomial a b := by
    ext j
    fin_cases j <;> simp [pairLogMonomial,Finsupp.add_apply] <;> omega
  rw [he,pairLogMonomial_apply_zero] at h'
  exact (mul_eq_zero.mp h').resolve_right (by exact_mod_cast (show a-1+1≠0 by omega))

lemma pairLogEval_inner_free (p : PairLogPolynomial) (h : pderiv 0 p=0) (a b : ℝ) :
    pairLogEval a b p=pairLogEval 0 b p := by
  rw [pairLogEval_grid p le_rfl,pairLogEval_grid p le_rfl]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : i=0
  · simp [hz]
  · rw [pairLogCoeff_inner_zero p h (Nat.pos_of_ne_zero hz),zero_mul,zero_mul,zero_mul,zero_mul]

/-- Finite independent outer-log polynomial representation extends the
homogeneous projected series continuously to the initial ratio zero. -/
theorem pairCharacteristicSum_tendsto_zero (D d τ : ℝ) (hd : 0<d)
    (c : ℕ→PairLogPolynomial) {K : ℕ} (hK : ∀ n,(c n).totalDegree≤K)
    (hg : PairGeometric c) (hfree : ∀ n,pderiv 0 (c n)=0) :
    Tendsto (pairCharacteristicSum D d τ c) (𝓝[>] 0) (𝓝 (pairLogEval 0 τ (c 0))) := by
  obtain ⟨A,hA,B,hB,hgeom⟩ := hg
  let F := pairGermCoeff c
  let w := pairCharacteristicOuterLog D d τ
  let H := fun t : ℝ=>∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
    ((0:ℝ)^a*w t^b) • F a b t
  have hw : ContinuousAt w 0 := by
    unfold w pairCharacteristicOuterLog
    apply continuousAt_const.sub
    have hx : ContinuousAt (fun t : ℝ=>1-D*t/d) 0 := continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const d)
    exact (Real.continuousAt_log (by simp [hd.ne'])).comp hx
  have hf (a b : ℕ) : ContinuousAt (F a b) 0 := by
    have hh := analytic_geometric_series_radius (fun n=>(c n).coeff (pairLogMonomial a b))
      hA.le hB (fun n=>(pairLogNorm_coeff_le _ _).trans (hgeom n))
    exact (hh 0 (by simpa using (show 0<1/(2*B) by positivity))).continuousAt
  have hH : ContinuousAt H 0 := by
    unfold H
    have hs {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι→ℝ→ℂ) (h : ∀ j∈s,ContinuousAt (f j) 0) : ContinuousAt (fun t=>∑ j∈s,f j t) 0 := by
      induction s using Finset.induction_on with
      | empty => simp; exact continuousAt_const
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk=>h k (Finset.mem_insert_of_mem hk))
    exact hs _ _ fun a _=>hs _ _ fun b _=>
      ((continuousAt_const.mul (hw.pow b))).smul (hf a b)
  have hF0 (a b : ℕ) : F a b 0=(c 0).coeff (pairLogMonomial a b) := by
    unfold F pairGermCoeff
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  have hH0 : H 0=pairLogEval 0 τ (c 0) := by
    unfold H
    simp only [w,pairCharacteristicOuterLog,mul_zero,zero_div,sub_zero,Real.log_one,hF0]
    rw [pairLogEval_grid _ (hK 0)]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero]
    ring
  rw [←hH0]
  apply (hH.continuousWithinAt : Tendsto H (𝓝[>] 0) (𝓝 (H 0))).congr'
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Set.Ioo 0 (1/(2*B)) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hn] with t ht
  have hBt : B*t<1 := by
    have hh := mul_lt_mul_of_pos_left ht.2 hB
    have he : B*(1/(2*B))=1/2 := by field_simp
    linarith
  have hh := pairGerm_hasSum c hK hA.le hB hgeom ht.1.le hBt 0 (w t)
  change _=pairCharacteristicSum D d τ c t
  unfold pairCharacteristicSum H
  rw [←hh.tsum_eq]
  apply tsum_congr
  intro n
  unfold pairCharacteristicTerm
  rw [pairLogEval_inner_free (c n) (hfree n) (pairCharacteristicInnerLog D d τ t)]
  simp [Complex.real_smul,w]

end MolecularGround
