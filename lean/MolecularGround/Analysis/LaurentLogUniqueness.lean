module
public import MolecularGround.Analysis.LaurentLogTail
open Filter Topology
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma eventually_pos_lt (r : ℝ) (hr : 0<r) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x ∧ x<r := by
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x<r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hlt] with x hx hx'
  exact ⟨hx,hx'⟩

lemma eventually_log_abs_ge_one : ∀ᶠ x : ℝ in 𝓝[>] 0, 1≤|Real.log x| := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with x hx
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma tendsto_finite_sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→E) (a : ι→E)
    (h : ∀ k∈s, Tendsto (f k) (𝓝[>] (0:ℝ)) (𝓝 (a k))) :
    Tendsto (fun x=>∑ k∈s,f k x) (𝓝[>] (0:ℝ)) (𝓝 (∑ k∈s,a k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:E)) (𝓝[>] 0) (𝓝 0))
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using
      (h k (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

lemma normalized_log_const_limit (v : E) (k p : ℕ) (hkp : k<p) :
    Tendsto (fun x : ℝ => (((Real.log x)^p)⁻¹*Real.log x^k) • v) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have hpow : Tendsto (fun x : ℝ => (Real.log x)⁻¹^(p-k)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.inv_apply,zero_pow (show p-k≠0 by omega)] using h.pow (p-k)
  have hv := hpow.smul (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[>] 0) (𝓝 v))
  rw [zero_smul] at hv
  apply hv.congr'
  filter_upwards [eventually_log_abs_ge_one] with x hx
  have hne : Real.log x≠0 := by intro h; simp [h] at hx; linarith
  congr 1
  rw [←inv_pow,show p=k+(p-k) by omega,pow_add]
  simp only [Nat.add_sub_cancel_left]
  field_simp [hne]
  rw [←mul_pow,one_div_mul_cancel hne,one_pow]

/-- Leading logarithmic coefficient of an analytic series is recovered
by its normalized real endpoint limit. -/
theorem normalized_leading_log_limit (F : LaurentLogSeries E) (p : ℕ)
    (hp : p≤F.logDegree) (hzero : ∀ k>p,F.coeff 0 k=0) :
    Tendsto (fun x : ℝ => ((Real.log x)^p)⁻¹ •
      ∑ k∈Finset.range (F.logDegree+1), (Real.log x)^k • (∑' n,x^n • F.coeff n k))
      (𝓝[>] 0) (𝓝 (F.coeff 0 p)) := by
  obtain ⟨C,hC,B,hB,h⟩ := F.geometric
  let f := fun k (x : ℝ) => (((Real.log x)^p)⁻¹*Real.log x^k) • F.coeff 0 k
  let g := fun k (x : ℝ) => (((Real.log x)^p)⁻¹*Real.log x^k) • (∑' n,x^(n+1) • F.coeff (n+1) k)
  have hglim (k : ℕ) : Tendsto (g k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_mul_log_polynomial_bound (K:=2*C*B) (by positivity) k
    filter_upwards [eventually_pos_lt (1/(2*B)) (by positivity),eventually_log_abs_ge_one] with x hx hlog
    have hBx : B*x≤1/2 := by
      have hmul := mul_le_mul_of_nonneg_left hx.2.le hB.le
      have he : B*(1/(2*B))=1/2 := by field_simp
      linarith
    have hnorm := norm_geometric_tail (fun n=>F.coeff n k) hC hB hx.1.le hBx (fun n=>h n k)
    have hinv : |((Real.log x)^p)⁻¹|≤1 := by
      rw [abs_inv,abs_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hlog)
    dsimp [g]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _ ≤ (1*|Real.log x|^k)*((2*C*B)*x) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hinv (by positivity)) hnorm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let a := fun k => if k=p then F.coeff 0 p else 0
  have hflim (k : ℕ) : Tendsto (f k) (𝓝[>] (0:ℝ)) (𝓝 (a k)) := by
    rcases lt_trichotomy k p with hk|hk|hk
    · simpa [f,a,hk.ne] using normalized_log_const_limit (F.coeff 0 k) k p hk
    · subst k
      simp only [a,ite_true]
      apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => F.coeff 0 p) (𝓝[>] 0) (𝓝 (F.coeff 0 p))).congr'
      filter_upwards [eventually_log_abs_ge_one] with x hx
      have hne : Real.log x≠0 := by intro he; simp [he] at hx; linarith
      simp [f,inv_mul_cancel₀ (pow_ne_zero p hne)]
    · simp [f,a,ne_of_gt hk,hzero k hk,tendsto_const_nhds]
  have hf := tendsto_finite_sum (Finset.range (F.logDegree+1)) f a (fun k _=>hflim k)
  have hg := tendsto_finite_sum (Finset.range (F.logDegree+1)) g (fun _=>0) (fun k _=>hglim k)
  have he : (∑ k∈Finset.range (F.logDegree+1), a k)=F.coeff 0 p := by
    simp [a,Finset.mem_range.2 (Nat.lt_succ_of_le hp)]
  rw [he] at hf
  simp only [Finset.sum_const_zero] at hg
  have ht := hf.add hg
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_pos_lt (1/(2*B)) (by positivity)] with x hx
  have hBx : B*x<1 := by
    have hmul := mul_lt_mul_of_pos_left hx.2 hB
    have he : B*(1/(2*B))=1/2 := by field_simp
    linarith
  rw [Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_tsum_eq_const_add_tail (fun n=>F.coeff n k) hC hB hx.1.le hBx (fun n=>h n k)]
  simp only [f,g,smul_add,smul_smul]


/-- The zeroth Laurent coefficient cannot have any nonzero log term if the
evaluation vanishes on a sufficiently small positive interval. -/
theorem coeff_zero_of_eval_zero (F : LaurentLogSeries E)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0,F.eval x=0) : ∀ k,F.coeff 0 k=0 := by
  classical
  intro k
  by_contra hne
  have hk : k≤F.logDegree := by
    by_contra! hlt
    exact hne (F.log_zero 0 k hlt)
  let p := Nat.findGreatest (fun j=>F.coeff 0 j≠0) F.logDegree
  have hp : p≤F.logDegree := Nat.findGreatest_le _
  have hpn : F.coeff 0 p≠0 := Nat.findGreatest_spec (P:=fun j=>F.coeff 0 j≠0) hk hne
  have hpz (j : ℕ) (hj : p<j) : F.coeff 0 j=0 := by
    by_cases hle : j≤F.logDegree
    · by_contra hn
      exact (not_le_of_gt hj) (Nat.le_findGreatest (P:=fun j=>F.coeff 0 j≠0) hle hn)
    · exact F.log_zero 0 j (lt_of_not_ge hle)
  have hlim := F.normalized_leading_log_limit p hp hpz
  have hlim0 : Tendsto (fun x : ℝ => ((Real.log x)^p)⁻¹ •
      ∑ j∈Finset.range (F.logDegree+1), (Real.log x)^j • (∑' n,x^n • F.coeff n j))
      (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:E)) (𝓝[>] 0) (𝓝 0)).congr'
    filter_upwards [hz,self_mem_nhdsWithin] with x hx hx0
    have hxpos : 0<x := hx0
    unfold eval evalWithLog at hx
    have hsum := (smul_eq_zero.1 hx).resolve_left (zpow_ne_zero _ hxpos.ne')
    rw [hsum,smul_zero]
  exact hpn (tendsto_nhds_unique hlim hlim0)

/-- Remove a finite prefix of coefficients, keeping a geometric bound. -/
def shift (F : LaurentLogSeries E) (n : ℕ) : LaurentLogSeries E where
  lower := F.lower+n
  logDegree := F.logDegree
  coeff := fun j k=>F.coeff (j+n) k
  log_zero := fun j k hk=>F.log_zero (j+n) k hk
  geometric := by
    obtain ⟨C,hC,B,hB,h⟩ := F.geometric
    refine ⟨C*B^n,by positivity,B,hB,fun j k=>(h (j+n) k).trans_eq ?_⟩
    rw [pow_add]
    ring

lemma eventually_eval_eq_shift (F : LaurentLogSeries E) (n : ℕ)
    (hz : ∀ j<n,∀ k,F.coeff j k=0) :
    F.eval =ᶠ[𝓝[>] (0:ℝ)] (F.shift n).eval := by
  obtain ⟨C,hC,B,hB,h⟩ := F.geometric
  filter_upwards [eventually_pos_lt (1/(2*B)) (by positivity)] with x hx
  have hBx : B*x<1 := by
    have hmul := mul_lt_mul_of_pos_left hx.2 hB
    have he : B*(1/(2*B))=1/2 := by field_simp
    linarith
  unfold eval evalWithLog
  simp only [shift]
  simp_rw [coeff_tsum_shift (fun j=>F.coeff j _) hC hB hx.1.le hBx (fun j=>h j _) n (fun j hj=>hz j hj _)]
  rw [zpow_add₀ hx.1.ne',zpow_natCast,←smul_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_smul,smul_smul,mul_comm]

/-- Uniqueness of the entire convergent Laurent-log coefficient expansion
on the positive real branch. No complex path or monodromy theorem is needed. -/
theorem all_coeff_zero_of_eval_zero (F : LaurentLogSeries E)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0,F.eval x=0) :
    ∀ n k,F.coeff n k=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hEq := F.eventually_eval_eq_shift n ih
    have hzero : ∀ᶠ x : ℝ in 𝓝[>] 0,(F.shift n).eval x=0 := by
      filter_upwards [hz,hEq] with x hx hEq
      exact hEq.symm.trans hx
    intro k
    simpa [shift] using (F.shift n).coeff_zero_of_eval_zero hzero k

end LaurentLogSeries
end MolecularGround
