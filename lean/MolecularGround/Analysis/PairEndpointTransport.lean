module
public import MolecularGround.Analysis.PairEndpointExpressionDerivatives
public import MolecularGround.Analysis.PairSolution
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairEndpointExpression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a₀ : E}

def add (G H : PairEndpointExpression E a₀) : PairEndpointExpression E a₀ :=
  sum ![G,H]

lemma eval_add (G H : PairEndpointExpression E a₀) (a : E) (u τ l : ℝ) :
    (G.add H).eval a u τ l=G.eval a u τ l+H.eval a u τ l := by
  simp [add,eval_sum,Fin.sum_univ_two]

def sub (G H : PairEndpointExpression E a₀) : PairEndpointExpression E a₀ :=
  G.add (H.constMul (-1))

lemma eval_sub (G H : PairEndpointExpression E a₀) (a : E) (u τ l : ℝ) :
    (G.sub H).eval a u τ l=G.eval a u τ l-H.eval a u τ l := by
  simp [sub,eval_add,eval_constMul,sub_eq_add_neg]

/-- A derivative along the ratio coordinate is the derivative
in the positive endpoint coordinate times -1/T. -/
lemma deriv_ratio_from_endpoint {f : ℝ→ℂ} {T u : ℝ} (hT : T≠0)
    (hf : DifferentiableAt ℝ f u) :
    deriv (fun t=>f (1-t/T)) (T*(1-u)) = (-T⁻¹:ℝ) • deriv f u := by
  have h : HasDerivAt (fun t : ℝ=>1-t/T) (-T⁻¹) (T*(1-u)) := by
    convert ((hasDerivAt_id (T*(1-u))).div_const T).const_sub 1 using 1
    · rfl
    · rw [one_div]
  have harg : 1-T*(1-u)/T=u := by field_simp; ring
  have hd := hf.hasDerivAt
  have hd' : HasDerivAt f (deriv f u) (1-T*(1-u)/T) := by rwa [harg]
  exact (hd'.scomp (T*(1-u)) (h:=fun t=>1-t/T) h).deriv

variable {m : ℕ} {a₀p : Config m×Config 1}

def transportZeroRight (D d : ℝ) (r i : ℕ) (p : (Config m×Config 1)×ℝ) : ℝ :=
  d*i+D*(d/D*(1-p.2))*(r+pairPhaseResidue D d p.1)-
    (d/D*(1-p.2))*(pairCrossNormalizedJoint (p.1,d/D*(1-p.2))-
      pairCrossNormalizedJoint (p.1,0))

lemma transportZeroRight_analytic (D d : ℝ) (r i : ℕ) (ha : a₀p∈pairNonparallel m) :
    AnalyticAt ℝ (transportZeroRight D d r i) (a₀p,0) := by
  have ht : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>d/D*(1-p.2)) (a₀p,0) :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_snd)
  have hκ := (pairPhaseResidue_analyticAt D d ha).comp
    (analyticAt_fst : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>p.1) (a₀p,0))
  have hQ : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>
      pairCrossNormalizedJoint (p.1,d/D*(1-p.2))) (a₀p,0) := by
    apply AnalyticAt.comp_of_eq (pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain ha (d/D)))
      (analyticAt_fst.prod ht)
    simp
  have hQ0 : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>pairCrossNormalizedJoint (p.1,0)) (a₀p,0) :=
    (pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain ha 0)).comp_of_eq
      (analyticAt_fst.prod analyticAt_const) rfl
  exact (analyticAt_const.add ((analyticAt_const.mul ht).mul (analyticAt_const.add hκ))).sub
    (ht.mul (hQ.sub hQ0))

/-- The true scalar transport in the right coordinate, written using
only smooth-angular/analytic coefficients, integer powers and Euler
derivatives. No free-log factor is introduced here. -/
def transportExpr (D d : ℝ) (r i : ℕ) (ha : a₀p∈pairNonparallel m)
    (G : PairEndpointExpression (Config m×Config 1) a₀p) :
    PairEndpointExpression (Config m×Config 1) a₀p :=
  let U : PairEndpointExpression (Config m×Config 1) a₀p :=
    analyticFactor (fun p=>((1-p.2:ℝ):ℂ))
      (by change AnalyticAt ℝ (Complex.ofRealCLM ∘ (fun p : (Config m×Config 1)×ℝ=>1-p.2)) (a₀p,0)
          exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub analyticAt_snd))
  let Z : PairEndpointExpression (Config m×Config 1) a₀p :=
    analyticFactor (fun p=>(transportZeroRight D d r i p:ℂ))
      (by change AnalyticAt ℝ (Complex.ofRealCLM ∘ transportZeroRight D d r i) (a₀p,0)
          exact (Complex.ofRealCLM.analyticAt _).comp (transportZeroRight_analytic D d r i ha))
  ((U.mul G.derivEuler).constMul (-d:ℝ)).sub (Z.mul G)

/-- Shifted scalar transport agrees with shifting the finite
right-end expression. The common exp(λκ) factor cancels from the
radial differentiation, because κ depends only on angles. -/
theorem transportExpr_shifted {D d : ℝ} (hD : 0<D) (hd : 0<d) (r i : ℕ)
    (ha : a₀p∈pairNonparallel m) (G : PairEndpointExpression (Config m×Config 1) a₀p) :
    ∀ᶠ p in 𝓝[{p : (Config m×Config 1)×ℝ | 0<p.2}] (a₀p,0),∀ τ lam : ℝ,
      pairTransport D d r i (fun q τ=>Real.exp (lam*pairPhaseResidue D d q.1) •
        G.shifted lam (q.1,1-q.2/(d/D)) τ) (p.1,d/D*(1-p.2)) τ =
      Real.exp (lam*pairPhaseResidue D d p.1) • (G.transportExpr D d r i ha).shifted lam p τ := by
  filter_upwards [G.deriv_shifted_uniform (0 : Config m×Config 1),self_mem_nhdsWithin] with p hp hp0
  intro τ lam
  let T := d/D
  have hT : T≠0 := (div_pos hd hD).ne'
  have hf : DifferentiableAt ℝ (fun u=>G.shifted lam (p.1,u) τ) p.2 :=
    ((hp τ lam).1.hasFDerivAt.comp (g:=fun q=>G.shifted lam q τ) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).differentiableAt
  have hEuler : p.2 • deriv (fun u=>G.shifted lam (p.1,u) τ) p.2=G.derivEuler.shifted lam p τ := by
    have h1 := ((hp τ lam).1.hasFDerivAt.comp (g:=fun q=>G.shifted lam q τ) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
    have h2 := h1.deriv
    change deriv (fun u=>G.shifted lam (p.1,u) τ) p.2 = _ at h2
    rw [h2]
    exact (hp τ lam).2.2
  have harg : 1-T*(1-p.2)/T=p.2 := by field_simp; ring
  have hder := deriv_ratio_from_endpoint hT hf
  let e := Real.exp (lam*pairPhaseResidue D d p.1)
  have hd' : deriv (fun s=>e • G.shifted lam (p.1,1-s/T) τ) (T*(1-p.2)) =
      e • ((-T⁻¹:ℝ) • deriv (fun u=>G.shifted lam (p.1,u) τ) p.2) := by
    change deriv (e • (fun s=>G.shifted lam (p.1,1-s/T) τ)) (T*(1-p.2)) = _
    rw [deriv_const_smul_field,hder]
  have hprod : (d-D*(T*(1-p.2)))*(T*(1-p.2))*(-T⁻¹)=-d*(1-p.2)*p.2 := by
    dsimp [T]
    field_simp [hD.ne',hd.ne']
    ring
  change ((d-D*(T*(1-p.2)))*(T*(1-p.2))) •
      deriv (fun s=>e • G.shifted lam (p.1,1-s/T) τ) (T*(1-p.2)) -
      transportZeroRight D d r i p • (e • G.shifted lam (p.1,1-T*(1-p.2)/T) τ) =
      e • (G.transportExpr D d r i ha).shifted lam p τ
  rw [hd',harg]
  have hExpr : (G.transportExpr D d r i ha).shifted lam p τ =
      ((-d:ℝ):ℂ)*((1-p.2:ℝ):ℂ)*G.derivEuler.shifted lam p τ-
        (transportZeroRight D d r i p:ℂ)*G.shifted lam p τ := by
    unfold shifted transportExpr
    simp only [eval_sub,eval_constMul,eval_mul _ _ _ (ne_of_gt hp0),eval_analyticFactor]
    ring
  rw [hExpr,←hEuler]
  rw [smul_comm _ e,smul_smul,smul_smul,mul_assoc,hprod]
  rw [smul_sub]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
  ring

end PairEndpointExpression
end MolecularGround
