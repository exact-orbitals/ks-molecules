module
public import MolecularGround.Analysis.PairEndpointChartChoice
open Filter Topology Set MvPolynomial MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
open PairEndpointExpression
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

theorem SecondExpansion.leading_chart_matches (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    {V : Set (Config m×Config 1)} (hVo : IsOpen V)
    (hV : V⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (F : (Config m×Config 1)×ℝ→ℝ→ℂ) (hF : IsPairAdmissiblePolynomial V (slow.rate/D) F 0)
    (he : ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ 0 n a.1 a.2) t)
    {a₀ : Config m×Config 1} (ha : a₀∈V)
    {G : PairEndpointExpression (Config m×Config 1) a₀} (hG : G.MatchesRight D slow.rate 0 F) (lam : ℝ) :
    G.MatchesRight D slow.rate lam (fun p τ=>Real.exp (lam*pairPhaseResidue D slow.rate p.1) • F p (τ+lam)) := by
  let d := slow.rate
  let r := slow.index
  let N := E.projectedLogDegreeBound slow.index slow.index
  let c := fun (j : Fin (N+1)) (a : Config m×Config 1)=>(E.shiftedLogPoly φ 0 0 a.1 a.2).coeff (pairLogMonomial 0 j.val)
  have hc j : ContDiffAt ℝ ∞ (c j) a₀ :=
    (((E.projectedLogPoly_smooth φ slow.index slow.index) (pairLogMonomial 0 j.val)).mono
      (hV.trans Set.inter_subset_left)).contDiffAt (hVo.mem_nhds ha)
  let Z := fun p : (Config m×Config 1)×ℝ=>(pairPhaseRegularUnit D d p.1 ((d/D)*(1-p.2)):ℂ)
  have hZ : AnalyticAt ℝ Z (a₀,0) := pairPhaseRegularUnit_endpoint_complex_analyticAt hD slow.rate_pos (hV ha).2
  have hre j : ContDiffAt ℝ ∞ (fun a=>(c j a).re) a₀ := Complex.reCLM.contDiff.contDiffAt.comp a₀ (hc j)
  have him j : ContDiffAt ℝ ∞ (fun a=>(c j a).im) a₀ := Complex.imCLM.contDiff.contDiffAt.comp a₀ (hc j)
  let H : PairEndpointExpression (Config m×Config 1) a₀ :=
    sum fun j : Fin (N+1) =>
      (term (fun a=>(c j a).re) Z (-(r:ℤ)) 0 j.val (hre j) hZ).add
      (term (fun a=>(c j a).im) (fun p=>Z p*Complex.I) (-(r:ℤ)) 0 j.val
        (him j) (hZ.mul analyticAt_const))
  have hH (lam : ℝ) : H.MatchesRight D d lam (fun p τ=>Real.exp (lam*pairPhaseResidue D d p.1) • F p (τ+lam)) := by
    unfold MatchesRight
    have hn : ∀ᶠ p : (Config m×Config 1)×ℝ in 𝓝[{p | 0<p.2}] (a₀,0),p.1∈V ∧ p.2<1 :=
      nhdsWithin_le_nhds (((hVo.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
    filter_upwards [hn,self_mem_nhdsWithin] with p hp hp0 τ
    let t := d/D*(1-p.2)
    have ht : t∈Ioo 0 (d/D) := ⟨mul_pos (div_pos slow.rate_pos hD) (sub_pos.2 hp.2),
      by dsimp [t];nlinarith [mul_pos (div_pos slow.rate_pos hD) (show 0<p.2 from hp0)]⟩
    rw [E.leading_continuation_formula hD hC hm levels inverse φ hφ hV F hF he hp.1 ht (τ+lam)]
    have hN : (E.shiftedLogPoly φ 0 0 p.1.1 p.1.2).totalDegree≤N := by
      simpa only [N,shiftedLogPoly,Nat.add_zero] using E.projectedLogPoly_degree φ slow.index slow.index p.1.1 p.1.2
    rw [pairLogEval_zero_inner_grid _ hN]
    unfold shifted H pairLeadingReducedFactor
    rw [show 1-D*(d/D*(1-p.2))/d=p.2 by field_simp [hD.ne',show d≠0 from slow.rate_pos.ne'];ring,Finset.mul_sum]
    congr 1
    rw [PairEndpointExpression.eval_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [PairEndpointExpression.eval_add,eval_term,eval_term]
    simp only [c,Z,r,d,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zpow,pow_zero,mul_one]
    rw [←Complex.re_add_im ((E.shiftedLogPoly φ 0 0 p.1.1 p.1.2).coeff (pairLogMonomial 0 j.val))]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero]

    ring
  have h0 : H.MatchesRight D d 0 F := by simpa using hH 0
  exact h0.same_shift hG (hH lam)

end MolecularGround.PairConeInitial
