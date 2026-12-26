module
public import MolecularGround.Analysis.PairEndpointDirectional
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairEndpointExpression
variable {m : ℕ} {a₀ : Config m×Config 1}
local notation "𝓐" => Config m×Config 1

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- The shifted operator is the shift of the same finite expression.
Angular differentiation of exp(λκ) supplies exactly λ κ', hence
the log u in the reduced angular derivative becomes log u+λ.
The radial and τ derivatives commute with translation directly. -/
theorem directionalExpr_shifted {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (ha : a₀∈pairNonparallel m) (v : 𝓐) (G : PairEndpointExpression 𝓐 a₀) :
    ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0),∀ τ lam : ℝ,
      pairDirectional D d (fun q τ=>Real.exp (lam*pairPhaseResidue D d q.1) •
        G.shifted lam (q.1,1-q.2/(d/D)) τ) v (p.1,d/D*(1-p.2)) τ =
      Real.exp (lam*pairPhaseResidue D d p.1) • (G.directionalExpr D d ha v).shifted lam p τ := by
  have hNP : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0),p.1∈pairNonparallel m :=
    nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually ((pairNonparallel_open m).mem_nhds ha))
  filter_upwards [G.deriv_shifted_uniform v,self_mem_nhdsWithin,hNP] with p hp hp0 hpNP
  intro τ lam
  let T := d/D
  have hT : T≠0 := (div_pos hd hD).ne'
  have harg : 1-T*(1-p.2)/T=p.2 := by field_simp; ring
  have hlogarg : 1-D*(T*(1-p.2))/d=p.2 := by dsimp [T]; field_simp [hD.ne',hd.ne']; ring
  let e := fun a : 𝓐=>Real.exp (lam*pairPhaseResidue D d a)
  let f := fun q : 𝓐×ℝ => fun τ=>e q.1 • G.shifted lam (q.1,1-q.2/T) τ
  have hval : f (p.1,T*(1-p.2)) τ=e p.1 • G.shifted lam p τ := by simp [f,harg]
  have hf : DifferentiableAt ℝ (fun u=>G.shifted lam (p.1,u) τ) p.2 :=
    ((hp τ lam).1.hasFDerivAt.comp (g:=fun q=>G.shifted lam q τ) p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).differentiableAt
  have hEuler : p.2 • deriv (fun u=>G.shifted lam (p.1,u) τ) p.2=G.derivEuler.shifted lam p τ := by
    have h := ((hp τ lam).1.hasFDerivAt.comp (g:=fun q=>G.shifted lam q τ) p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt.deriv
    change deriv (fun u=>G.shifted lam (p.1,u) τ) p.2 = _ at h
    rw [h]
    exact (hp τ lam).2.2
  have hrad : deriv (fun s=>f (p.1,s) τ) (T*(1-p.2)) =
      e p.1 • ((-T⁻¹:ℝ) • deriv (fun u=>G.shifted lam (p.1,u) τ) p.2) := by
    change deriv (e p.1 • (fun s=>G.shifted lam (p.1,1-s/T) τ)) (T*(1-p.2)) = _
    rw [deriv_const_smul_field,deriv_ratio_from_endpoint hT hf]
  have htau : deriv (f (p.1,T*(1-p.2))) τ =
      e p.1 • G.derivTau.shifted lam p τ := by
    change deriv (e p.1 • G.shifted lam (p.1,1-T*(1-p.2)/T)) τ=_
    rw [deriv_const_smul_field,harg,derivTau_shifted]
  have hA := ((hp τ lam).1.hasFDerivAt.comp (g:=fun q=>G.shifted lam q τ) (f:=fun b : 𝓐=>(b,p.2)) p.1
    (hasFDerivAt_prodMk_left p.1 p.2))
  have he := (((pairPhaseResidue_analyticAt D d hpNP).differentiableAt.hasFDerivAt.const_mul lam).exp)
  have hangular : fderiv ℝ (fun b=>f (b,T*(1-p.2)) τ) p.1 v =
      e p.1 • ((G.derivAngular v).shifted lam p τ +
        (lam*κDerivative D d v p.1) • G.shifted lam p τ) := by
    have h0 : (fun b=>f (b,T*(1-p.2)) τ)=fun b=>e b • G.shifted lam (b,p.2) τ := by
      funext b; simp [f,harg]
    rw [h0]
    have hA' : HasFDerivAt (fun b : 𝓐=>G.shifted lam (b,p.2) τ) _ p.1 := hA
    have he' : HasFDerivAt e _ p.1 := he
    have hprod := he'.smul hA'
    change (fderiv ℝ (e • fun b=>G.shifted lam (b,p.2) τ) p.1) v=_
    rw [hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.smulRight_apply,
      smul_eq_mul,smul_add,smul_smul]
    rw [(hp τ lam).2.1]
    simp only [e,κDerivative]
    module
  have hInv : 1-T*(1-p.2)/T = p.2 := harg
  have hRadFactor : T*(1-p.2)*(-T⁻¹)=-(p.2⁻¹-1)*p.2 := by
    field_simp [hT,ne_of_gt hp0]
  change pairDirectional D d f v (p.1,T*(1-p.2)) τ=_
  unfold pairDirectional pairReducedAngular pairReducedRatio
  simp only [Prod.fst,Prod.snd]
  rw [hangular,hrad,htau,hval,hlogarg,hInv]
  have hScale' : T*(1-p.2)*pairPhaseResidue D d p.1/(T-T*(1-p.2))=
      (p.2⁻¹-1)*pairPhaseResidue D d p.1 := by
    rw [mul_div_assoc]
    field_simp [hT,ne_of_gt hp0]
    ring
  rw [show d/D=T from rfl,hScale']
  have hr : (T*(1-p.2)) • (e p.1 • ((-T⁻¹:ℝ) • deriv (fun u=>G.shifted lam (p.1,u) τ) p.2)) =
      e p.1 • ((-(p.2⁻¹-1):ℝ) • G.derivEuler.shifted lam p τ) := by
    rw [←hEuler,smul_comm _ (e p.1),smul_smul,smul_smul,mul_assoc,hRadFactor,←smul_smul,←smul_smul]
  rw [hr]
  change _ = e p.1 • (G.directionalExpr D d ha v).eval p.1 p.2 (τ+lam) (Real.log p.2+lam)
  rw [eval_directionalExpr D d ha v G (ne_of_gt hp0)]
  simp only [shifted,Prod.eta,κDerivative,xDerivative,yDerivative,e,Complex.real_smul,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end PairEndpointExpression
end MolecularGround
