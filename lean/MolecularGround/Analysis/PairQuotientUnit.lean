module
public import MolecularGround.Analysis.PairLeadingAdmissible
public import MolecularGround.Analysis.PairFiniteLaurentEval
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

def pairQuotientUnit {m : ℕ} (D d : ℝ) (j i : ℕ)
    (p : (Config m×Config 1)×ℝ) : ℝ :=
  (pairLeadingReducedFactor D d (i+j) p *
    Real.exp (pairPhaseResidue D d p.1*Real.log (1-D*p.2/d)))⁻¹

lemma pairQuotientUnit_analyticAt {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ)
    {a : Config m×Config 1} (ha : a∈pairNonparallel m) :
    AnalyticAt ℝ (pairQuotientUnit D d j i) (a,0) := by
  have hu : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d) (a,0) :=
    analyticAt_const.sub ((analyticAt_const.mul ((ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ).analyticAt _)).div analyticAt_const hd.ne')
  have hul : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>Real.log (1-D*p.2/d)) (a,0) :=
    by
      have hp : 0 < (fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d) (a,0) := by simp
      exact AnalyticAt.comp (f:=fun p : (Config m×Config 1)×ℝ=>1-D*p.2/d)
        (g:=Real.log) (analyticAt_log hp) hu
  have hc (t : ℝ) : AnalyticAt ℝ (fun a : Config m×Config 1=>pairCrossNormalizedJoint (a,t)) a :=
    AnalyticAt.comp (f:=fun b : Config m×Config 1=>(b,t))
      (pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain ha t))
      (analyticAt_id.prod analyticAt_const)
  have hκ : AnalyticAt ℝ (pairPhaseResidue D d) a :=
    ((hc _).sub (hc _)).div_const
  have hκ' : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>pairPhaseResidue D d p.1) (a,0) :=
    AnalyticAt.comp (f:=fun p : (Config m×Config 1)×ℝ=>p.1)
      (g:=pairPhaseResidue D d) hκ ((ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ).analyticAt (a,0))
  have he : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>
      Real.exp (pairPhaseResidue D d p.1*Real.log (1-D*p.2/d))) (a,0) :=
    (hκ'.mul hul).rexp
  have h := (pairLeadingReducedFactor_analyticAt hD hd (i+j) ha le_rfl (div_pos hd hD)).mul he
  unfold pairQuotientUnit
  refine h.inv (mul_ne_zero ?_ (Real.exp_pos _).ne')
  simpa [pairLeadingReducedFactor] using (pairPhaseRegularUnit_pos D d a 0).ne' 

lemma pairQuotientUnit_mul {m : ℕ} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (j i : ℕ) (a : Config m×Config 1) {t : ℝ} (ht : 0<t) (ht' : t<d/D) (z : ℂ) :
    z/(pairPhysicalFactor D d j i a t:ℂ) =
      t^(-(i:ℤ)) • ((pairQuotientUnit D d j i (a,t):ℂ)*z) := by
  rw [pairPhysicalFactor_eq_zpow hD hd j i a ht']
  unfold pairQuotientUnit pairLeadingReducedFactor
  simp only [Prod.fst,Prod.snd,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_zpow,Complex.ofReal_pow,zpow_neg,zpow_natCast]
  ring

end MolecularGround
