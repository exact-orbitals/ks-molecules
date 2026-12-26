module
public import MolecularGround.Analysis.PairGeneratingODE
public import MolecularGround.Analysis.PairGeneratingBounds
public import MolecularGround.Analysis.PairJetGrowth
open MvPolynomial Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Any finite-log-degree geometric coefficient solution of the
projected recurrence yields the characteristic transport equation
on a positive ratio interval, uniformly over the free characteristic
log τ. No additional convergence assumption is required. -/
theorem pairGeneratingODE_of_geometric (D d : ℝ) (hD : 0<D) (hd : 0<d)
    (c g : ℕ→PairLogPolynomial) (u : ℕ→ℂ) (i j₀ : ℕ)
    {K : ℕ} (hK : ∀ n,(c n).totalDegree≤K) (hgK : ∀ n,(g n).totalDegree≤K)
    (hc : PairGeometric c) (hg : PairGeometric g) (hu : ScalarGeometric u)
    (hrec : ∀ n : ℕ,
      (d:ℂ) • (((n:ℂ)-i) • c n+pderiv 0 (c n)) =
        g n+(if 0<n then (D:ℂ) • (((j₀+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) else 0)-
        ∑ k∈Finset.range (n-1),u (n-k-2) • c k) :
    ∃ R>0,∀ τ t,0<t → t<R →
      ((d-D*t)*t) • deriv (pairCharacteristicSum D d τ c) t+
        ((t:ℂ)^2*pairPowerSum u t-(D*t*(j₀:ℕ):ℝ)-(d*(i:ℕ):ℝ))*
          pairCharacteristicSum D d τ c t=pairCharacteristicSum D d τ g t := by
  obtain ⟨A,hA,B,hB,hc⟩ := hc
  obtain ⟨C,hC,E,hE,hg⟩ := hg
  obtain ⟨U,hU,F,hF,hu⟩ := hu
  let M := max B (max E F)
  have hM : 0<M := hB.trans_le (le_max_left _ _)
  have hcm (n : ℕ) : pairLogNorm (c n)≤A*M^n := (hc n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (le_max_left _ _) n) hA.le)
  have hgm (n : ℕ) : pairLogNorm (g n)≤C*M^n := (hg n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE.le ((le_max_left E F).trans (le_max_right B _)) n) hC.le)
  have hum (n : ℕ) : ‖u n‖≤U*M^n := (hu n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF.le ((le_max_right E F).trans (le_max_right B _)) n) hU.le)
  let R := min (d/(2*D)) (1/(2*M))
  refine ⟨R,lt_min (by positivity) (by positivity),fun τ t ht htR=>?_⟩
  have htD : t<d/(2*D) := htR.trans_le (min_le_left _ _)
  have htD' : t<d/D := htD.trans (by apply (div_lt_div_iff₀ (by positivity : 0<2*D) hD).2; nlinarith)
  have hMt : 2*M*t<1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0<2*M)).1 (htR.trans_le (min_le_right _ _))
  have hMt' : M*t<1 := by nlinarith [mul_pos hM ht]
  let a := pairCharacteristicInnerLog D d τ t
  let b := pairCharacteristicOuterLog D d τ t
  obtain ⟨Ac,hAc,hce⟩ := pairLogEval_geometric_bound c hK hA.le hcm a b
  obtain ⟨Ag,hAg,hge⟩ := pairLogEval_geometric_bound g hgK hC.le hgm a b
  have hv (n : ℕ) : pairLogNorm (pderiv 0 (c n))≤((K:ℝ)*A)*M^n :=
    ((pairLogNorm_pderiv_le (c n) 0 (hK n)).trans (mul_le_mul_of_nonneg_left (hcm n) (by positivity))).trans_eq (by ring)
  have hw (n : ℕ) : pairLogNorm (pderiv 1 (c n))≤((K:ℝ)*A)*M^n :=
    ((pairLogNorm_pderiv_le (c n) 1 (hK n)).trans (mul_le_mul_of_nonneg_left (hcm n) (by positivity))).trans_eq (by ring)
  obtain ⟨Av,hAv,hve⟩ := pairLogEval_geometric_bound (fun n=>pderiv 0 (c n))
    (fun n=>(pairPDeriv_degree_le _ _).trans (hK n)) (by positivity) hv a b
  obtain ⟨Aw,hAw,hwe⟩ := pairLogEval_geometric_bound (fun n=>pderiv 1 (c n))
    (fun n=>(pairPDeriv_degree_le _ _).trans (hK n)) (by positivity) hw a b
  have hder := pairCharacteristicSum_hasDerivAt D d τ hD hd c hK hA.le hM ht htD hMt hcm
  refine pairGeneratingODE D d τ c g u i j₀ hD hd ht htD' hrec hder ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact pairPowerTerm_summable_norm _ hAc hM ht.le hMt' hce
  · exact pairPowerMoment_summable _ hAc hM ht.le hMt hce
  · exact pairPowerTerm_summable _ hAv hM ht.le hMt' hve
  · exact pairPowerTerm_summable _ hAw hM ht.le hMt' hwe
  · exact pairPowerTerm_summable _ hAg hM ht.le hMt' hge
  · exact pairPowerTerm_summable_norm u hU.le hM ht.le hMt' hum
  · exact pairPowerTerm_summable _ (mul_nonneg hU.le hAc) (by positivity : 0<2*M) ht.le hMt
      (pairCrossConvolution_geometric u _ hU.le hAc hM hum hce)
end MolecularGround
