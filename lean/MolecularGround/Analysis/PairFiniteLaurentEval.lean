module
public import MolecularGround.Analysis.PairFiniteLaurentProduct
open Filter Topology Metric
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The product/convolution sequence has its analytic sum on a
common positive radius, with the logarithm still independent. -/
theorem pairFiniteLaurentSeries_eval (c : ι→ℕ→E→ℂ) (h : ι→E×ℝ→ℂ)
    (logPow : ι→ℕ) (pmin : ℤ) (K : ℕ) (hK : ∀ j,logPow j≤K) (a : E)
    (hc : ∀ j,ScalarGeometric (fun n=>c j n a)) (hh : ∀ j,AnalyticAt ℝ (h j) (a,0)) :
    ∃ R>0,∀ t,0<t → t<R → ∀ l : ℝ,
      (pairFiniteLaurentSeries c h logPow pmin K hK a hc hh).evalWithLog t l =
        t^pmin • ∑ j,l^(logPow j) • (h j (a,t) * pairPowerSum (fun n=>c j n a) t) := by
  classical
  have hcg := hc
  choose A hA B hB hc' using hcg
  choose U hU F hF ht using fun j=>complexRadialTaylor_geometric (hh j)
  choose r hr hsum using fun j=>complexRadialTaylor_hasSum (hh j)
  obtain ⟨S,hS,hSr⟩ := JointLaurentSection.finite_common_radius r hr
  obtain ⟨M,hM,hBM,hFM⟩ := exists_common_bound hB hF
  refine ⟨min S (1/(2*M)),lt_min hS (by positivity),fun t ht' htR l=>?_⟩
  have hMt : 2*M*t<1 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*M)).1 (htR.trans_le (min_le_right _ _))
    nlinarith
  have hMt' : M*t<1 := by linarith [mul_pos hM ht']
  let jconv (j : ι) := pairCrossConvolution
    (fun n=>complexRadialTaylor (h j) n a) (fun n=>c j n a)
  have hcm (j : ι) (n : ℕ) : ‖c j n a‖≤A j*M^n :=
    (hc' j n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB j).le (hBM j) _) (hA j).le)
  have hfm (j : ι) (n : ℕ) : ‖complexRadialTaylor (h j) n a‖≤U j*M^n :=
    (ht j n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF j).le (hFM j) _) (hU j).le)
  have hs (j : ι) :
      HasSum (fun n=>t^n • jconv j n) (h j (a,t)*pairPowerSum (fun n=>c j n a) t) := by
    have h1 := pairPowerTerm_summable_norm _ (hU j).le hM ht'.le hMt' (hfm j)
    have h2 := pairPowerTerm_summable_norm _ (hA j).le hM ht'.le hMt' (hcm j)
    have h3 := pairPowerSum_convolution (fun n=>complexRadialTaylor (h j) n a) (fun n=>c j n a) t h1 h2
    have h4 := pairPowerTerm_summable (jconv j) (mul_nonneg (hU j).le (hA j).le) (by positivity : 0<2*M)
      ht'.le hMt (pairCrossConvolution_geometric _ _ (hU j).le (hA j).le hM (hfm j) (hcm j))
    have h5 := hsum j t (by rw [abs_of_pos ht']; exact htR.trans_le ((min_le_left _ _).trans (hSr j)))
    have h6 : pairPowerSum (fun n=>complexRadialTaylor (h j) n a) t=h j (a,t) := by
      simpa only [pairPowerSum,Complex.real_smul,Complex.ofReal_pow] using h5.tsum_eq
    rw [h6] at h3
    have h4' : HasSum (pairPowerTerm (jconv j) t) (pairPowerSum (jconv j) t) := h4.hasSum
    change h j (a,t)*pairPowerSum (fun n=>c j n a) t=pairPowerSum (jconv j) t at h3
    rw [←h3] at h4'
    convert h4' using 1
    funext n
    simp [pairPowerTerm,Complex.real_smul]
  have hcs (k : ℕ) :
      (∑' n,t^n • pairFiniteLaurentCoeff c h logPow n k a) =
        ∑ j,if logPow j=k then h j (a,t)*pairPowerSum (fun n=>c j n a) t else 0 := by
    have hsum' := LaurentLogSeries.hasSum_finset (Finset.univ:Finset ι)
      (fun j n=>if logPow j=k then t^n • jconv j n else 0)
      (fun j=>if logPow j=k then h j (a,t)*pairPowerSum (fun n=>c j n a) t else 0)
      (fun j _=>by by_cases he : logPow j=k
                   · simpa only [if_pos he] using hs j
                   · simp [he])
    convert hsum'.tsum_eq using 1
    congr 1
    funext n
    unfold pairFiniteLaurentCoeff
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : logPow j=k <;> simp [he,jconv]
  unfold LaurentLogSeries.evalWithLog
  simp only [pairFiniteLaurentSeries,hcs,Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (logPow j)]
  · simp
  · intro k hk hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (Finset.mem_range.2 (Nat.lt_succ_of_le (hK j)))).elim
end MolecularGround
