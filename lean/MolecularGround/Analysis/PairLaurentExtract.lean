module
public import MolecularGround.Analysis.PairComplexRadialTaylor
public import MolecularGround.Analysis.PairLaurentPrimitiveSection
public import MolecularGround.Analysis.PairGeneratingSeries
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace JointLaurentSection
variable {a₀ : E}

/-- Extract the coefficient of a fixed integer Laurent power
and logarithmic degree; smaller Laurent powers are absent. -/
def extractCoeff (G : JointLaurentSection E ℂ a₀) (pmin : ℤ)
    (n k : ℕ) (a : E) : ℂ :=
  ∑ j : Fin G.size,
    if G.logPower j=k ∧ (G.power j-pmin).toNat≤n then
      G.angular j a • complexRadialTaylor (G.analytic j) (n-(G.power j-pmin).toNat) a
    else 0

def extractLogDegree (G : JointLaurentSection E ℂ a₀) : ℕ :=
  ∑ j : Fin G.size,G.logPower j

lemma extract_log_bound (G : JointLaurentSection E ℂ a₀) (j : Fin G.size) :
    G.logPower j≤G.extractLogDegree :=
  Finset.single_le_sum (fun i _=>Nat.zero_le _) (Finset.mem_univ j)

lemma extractCoeff_log_zero (G : JointLaurentSection E ℂ a₀) (pmin : ℤ) (n k : ℕ)
    (hk : G.extractLogDegree<k) (a : E) : G.extractCoeff pmin n k a=0 := by
  unfold extractCoeff
  apply Finset.sum_eq_zero
  intro j _
  have hn : G.logPower j≠k := ne_of_lt ((G.extract_log_bound j).trans_lt hk)
  simp [hn]

/-- The extracted coefficients are smooth functions of the angles. -/
lemma extractCoeff_smooth (G : JointLaurentSection E ℂ a₀) (pmin : ℤ) (n k : ℕ) :
    ContDiffAt ℝ ∞ (G.extractCoeff pmin n k) a₀ := by
  have hs {ι : Type} [DecidableEq ι] (s : Finset ι) (h : ι→E→ℂ)
      (hc : ∀ j∈s,ContDiffAt ℝ ∞ (h j) a₀) : ContDiffAt ℝ ∞ (fun a=>∑ j∈s,h j a) a₀ := by
    induction s using Finset.induction_on with
    | empty => simp; exact contDiffAt_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hc j (Finset.mem_insert_self _ _)).add (ih fun k hk=>hc k (Finset.mem_insert_of_mem hk))
  unfold extractCoeff
  apply hs
  intro j _
  by_cases h : G.logPower j=k ∧ (G.power j-pmin).toNat≤n
  · simp only [if_pos h]
    exact (G.angular_smooth j).smul (complexRadialTaylor_smooth (G.analytic_at j) _)
  · simp only [if_neg h]
    exact contDiffAt_const

/-- Geometric bounds hold at the angular center. No unjustified
uniform-in-angle inference is used. -/
lemma extractCoeff_geometric (G : JointLaurentSection E ℂ a₀) (pmin : ℤ) (a : E)
    (ha : ∀ j,AnalyticAt ℝ (G.analytic j) (a,0)) :
    ∃ C≥0,∃ B>0,∀ n k,‖G.extractCoeff pmin n k a‖≤C*B^n := by
  choose A hA B hB hgeom using fun j : Fin G.size=>complexRadialTaylor_geometric (ha j)
  let M := 1+∑ j,B j
  have hM : 1≤M := by dsimp [M]; have h := Finset.sum_nonneg (s:=(Finset.univ:Finset (Fin G.size))) (fun j _=>(hB j).le); linarith
  have hM0 : 0<M := zero_lt_one.trans_le hM
  have hBM (j : Fin G.size) : B j≤M := by
    have hh : B j≤∑ i,B i := Finset.single_le_sum (fun i _=>(hB i).le) (Finset.mem_univ j)
    dsimp [M]; linarith
  let C := ∑ j,|G.angular j a| *A j
  refine ⟨C,Finset.sum_nonneg (fun j _=>mul_nonneg (abs_nonneg _) (hA j).le),M,hM0,fun n k=>?_⟩
  unfold extractCoeff
  refine (norm_sum_le _ _).trans ?_
  rw [show C*M^n=∑ j,(|G.angular j a| *A j)*M^n by simp [C,Finset.sum_mul]]
  apply Finset.sum_le_sum
  intro j _
  by_cases hh : G.logPower j=k ∧ (G.power j-pmin).toNat≤n
  · rw [if_pos hh,norm_smul,Real.norm_eq_abs]
    have h1 := hgeom j (n-(G.power j-pmin).toNat)
    have h2 : B j^(n-(G.power j-pmin).toNat)≤M^n :=
      (pow_le_pow_left₀ (hB j).le (hBM j) _).trans
        (pow_le_pow_right₀ hM (Nat.sub_le _ _))
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hA j).le) (abs_nonneg _)).trans_eq (by ring))
  · rw [if_neg hh,norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (hA j).le) (pow_nonneg hM0.le _)

def extractSeries (G : JointLaurentSection E ℂ a₀) (pmin : ℤ) (a : E)
    (ha : ∀ j,AnalyticAt ℝ (G.analytic j) (a,0)) : LaurentLogSeries ℂ :=
  ⟨pmin,G.extractLogDegree,fun n k=>G.extractCoeff pmin n k a,
    fun n k hk=>G.extractCoeff_log_zero pmin n k hk a,G.extractCoeff_geometric pmin a ha⟩

/-- The endpoint log is an independent symbol, not a radial argument. -/
def evalWithLog (G : JointLaurentSection E ℂ a₀) (a : E) (t l : ℝ) : ℂ :=
  ∑ j : Fin G.size,(G.angular j a*(t^G.power j*l^G.logPower j)) • G.analytic j (a,t)

/-- Exact coefficient extraction: the finite Laurent-log section
is represented by its extracted convergent series at the angular center. -/
theorem extractSeries_evalWithLog (G : JointLaurentSection E ℂ a₀) (pmin : ℤ) (a : E)
    (ha : ∀ j,AnalyticAt ℝ (G.analytic j) (a,0))
    (hp : ∀ j,pmin≤G.power j) :
    ∃ R>0,∀ t,0<t → t<R → ∀ l,(G.extractSeries pmin a ha).evalWithLog t l=G.evalWithLog a t l := by
  choose r hr hsum using fun j : Fin G.size=>complexRadialTaylor_hasSum (ha j)
  obtain ⟨R,hR,hRr⟩ := finite_common_radius r hr
  refine ⟨R,hR,fun t ht htR l=>?_⟩
  let d := fun j=>(G.power j-pmin).toNat
  have hd (j : Fin G.size) : pmin+(d j:ℤ)=G.power j := by
    dsimp [d]
    rw [Int.toNat_of_nonneg (by linarith [hp j])]
    ring
  have hs (j : Fin G.size) : HasSum
      (fun n=>t^n • (if d j≤n then complexRadialTaylor (G.analytic j) (n-d j) a else 0))
      (t^(d j) • G.analytic j (a,t)) := by
    have h := hsum j t (by rw [abs_of_pos ht]; exact htR.trans_le (hRr j))
    have hh : Summable (pairPowerTerm (fun n=>complexRadialTaylor (G.analytic j) n a) t) := by
      convert h.summable using 1
      funext n
      simp [pairPowerTerm,Complex.real_smul,Complex.ofReal_pow]
    have hsh := pairPowerSum_shift _ t (d j) hh
    have heq : pairPowerSum (fun n=>complexRadialTaylor (G.analytic j) n a) t=G.analytic j (a,t) := by
      unfold pairPowerSum
      simpa only [Complex.real_smul,Complex.ofReal_pow] using h.tsum_eq
    rw [heq] at hsh
    convert hsh using 1
    · funext n
      simp [pairPowerTerm,Complex.real_smul,Complex.ofReal_pow]
    · simp [Complex.real_smul,Complex.ofReal_pow]
  have hsumk (k : ℕ) : HasSum (fun n=>t^n • G.extractCoeff pmin n k a)
      (∑ j : Fin G.size,if G.logPower j=k then G.angular j a • (t^(d j) • G.analytic j (a,t)) else 0) := by
    have he := LaurentLogSeries.hasSum_finset Finset.univ
      (fun j n=>if G.logPower j=k then G.angular j a •
        (t^n • (if d j≤n then complexRadialTaylor (G.analytic j) (n-d j) a else 0)) else 0)
      (fun j=>if G.logPower j=k then G.angular j a • (t^(d j) • G.analytic j (a,t)) else 0)
      (fun j _=>by
        by_cases hj : G.logPower j=k
        · simpa only [if_pos hj] using (hs j).const_smul (G.angular j a)
        · simp [hj])
    convert he using 1
    funext n
    unfold extractCoeff
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : G.logPower j=k <;> by_cases hn : d j≤n <;>
      simp [hj,hn,d,smul_smul,mul_comm] <;> ring
  unfold LaurentLogSeries.evalWithLog
  change t^pmin • (∑ k∈Finset.range (G.extractLogDegree+1),l^k •
    (∑' n,t^n • G.extractCoeff pmin n k a))=_
  simp_rw [(hsumk _).tsum_eq,Finset.smul_sum]
  rw [Finset.sum_comm]
  unfold JointLaurentSection.evalWithLog
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (G.logPower j)]
  · simp only [if_pos rfl]
    simp only [if_true,smul_smul]
    have hp' : t^pmin*t^(d j)=t^(G.power j) := by rw [←zpow_natCast,←zpow_add₀ ht.ne',hd j]
    rw [←hp']
    congr 1
    ring
  · intro k hk hne
    simp [Ne.symm hne]
  · intro hk
    exfalso
    apply hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (G.extract_log_bound j))
theorem extractSeries_eval (G : JointLaurentSection E ℂ a₀) (pmin : ℤ) (a : E)
    (ha : ∀ j,AnalyticAt ℝ (G.analytic j) (a,0))
    (hp : ∀ j,pmin≤G.power j) :
    ∃ R>0,∀ t,0<t → t<R → (G.extractSeries pmin a ha).eval t=G.eval a t := by
  obtain ⟨R,hR,h⟩ := G.extractSeries_evalWithLog pmin a ha hp
  exact ⟨R,hR,fun t ht htR=>h t ht htR (Real.log t)⟩
end JointLaurentSection
end MolecularGround
