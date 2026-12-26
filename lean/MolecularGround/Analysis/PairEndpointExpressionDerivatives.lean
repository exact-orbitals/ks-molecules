module
public import MolecularGround.Analysis.PairEndpointExpressionZero
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairEndpointExpression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a₀ : E}

def derivTau (G : PairEndpointExpression E a₀) :
    PairEndpointExpression E a₀ :=
  ⟨⟨G.size,G.angular,G.angular_smooth,fun j p=>(G.tauPower j:ℝ) • G.analytic j p,
    fun j=>(show AnalyticAt ℝ (fun _ : E×ℝ=>(G.tauPower j:ℝ)) (a₀,0) from analyticAt_const).smul
      (G.analytic_at j),G.power,G.logPower⟩,fun j=>G.tauPower j-1⟩

lemma derivTau_shifted (G : PairEndpointExpression E a₀) (lam : ℝ) (p : E×ℝ) (τ : ℝ) :
    deriv (G.shifted lam p) τ=(G.derivTau).shifted lam p τ := by
  have he : G.shifted lam p=fun s=>∑ j : Fin G.size,(s+lam)^G.tauPower j •
      ((G.angular j p.1*(p.2^G.power j*(Real.log p.2+lam)^G.logPower j)) • G.analytic j p) := by
    funext s
    unfold shifted eval
    exact Finset.sum_congr rfl fun j _=>by rw [smul_smul]; congr 1; ring
  rw [he]
  have h := HasDerivAt.fun_sum fun j (_ : j∈Finset.univ)=>
    ((((hasDerivAt_id τ).add_const lam).fun_pow (G.tauPower j)).smul_const
      ((G.angular j p.1*(p.2^G.power j*(Real.log p.2+lam)^G.logPower j)) • G.analytic j p))
  simp only [id_eq] at h
  rw [h.deriv,shifted,eval]
  simp only [derivTau,smul_smul,mul_one]
  exact Finset.sum_congr rfl fun j _=>by congr 1; ring

def derivAngular (G : PairEndpointExpression E a₀) (v : E) :
    PairEndpointExpression E a₀ :=
  ofIndex (ι:=Fin G.size ⊕ Fin G.size)
    (Sum.elim (fun j a=>fderiv ℝ (G.angular j) a v) G.angular)
    (Sum.elim G.analytic fun j p=>fderiv ℝ (G.analytic j) p (v,0))
    (Sum.elim G.power G.power) (Sum.elim G.logPower G.logPower)
    (Sum.elim G.tauPower G.tauPower)
    (by
      rintro (j | j)
      · exact ((G.angular_smooth j).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
      · exact G.angular_smooth j)
    (by
      rintro (j | j)
      · exact G.analytic_at j
      · exact analyticAt_fderiv_apply (G.analytic_at j) _)

def derivEuler (G : PairEndpointExpression E a₀) :
    PairEndpointExpression E a₀ :=
  ofIndex (ι:=Fin G.size ⊕ Fin G.size ⊕ Fin G.size)
    (Sum.elim G.angular (Sum.elim G.angular G.angular))
    (Sum.elim (fun j p=>(G.power j:ℝ) • G.analytic j p)
      (Sum.elim (fun j p=>(G.logPower j:ℝ) • G.analytic j p)
        fun j p=>p.2 • fderiv ℝ (G.analytic j) p (0,1)))
    (Sum.elim G.power (Sum.elim G.power G.power))
    (Sum.elim G.logPower (Sum.elim (fun j=>G.logPower j-1) G.logPower))
    (Sum.elim G.tauPower (Sum.elim G.tauPower G.tauPower))
    (by rintro (j | j | j) <;> exact G.angular_smooth j)
    (by
      rintro (j | j | j)
      · exact (show AnalyticAt ℝ (fun _ : E×ℝ=>(G.power j:ℝ)) (a₀,0) from analyticAt_const).smul (G.analytic_at j)
      · exact (show AnalyticAt ℝ (fun _ : E×ℝ=>(G.logPower j:ℝ)) (a₀,0) from analyticAt_const).smul (G.analytic_at j)
      · exact analyticAt_snd.smul (analyticAt_fderiv_apply (G.analytic_at j) _))

/-- The derivatives commute with translation, on a common tube
independent of both free logarithms. This follows by differentiating
only the finite factors, not by a pointwise-to-uniform inference. -/
theorem deriv_shifted_uniform (G : PairEndpointExpression E a₀) (v : E) :
    ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),∀ τ lam : ℝ,
      DifferentiableAt ℝ (fun p=>G.shifted lam p τ) p ∧
      fderiv ℝ (fun p=>G.shifted lam p τ) p (v,0)=(G.derivAngular v).shifted lam p τ ∧
      p.2 • fderiv ℝ (fun p=>G.shifted lam p τ) p (0,1)=G.derivEuler.shifted lam p τ := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (eventually_differentiableAt_section G.angular_smooth G.analytic_at)] with p hp0 hp
  intro τ lam
  let m (j : Fin G.size) (u : ℝ) :=
    u^G.power j*(Real.log u+lam)^G.logPower j*(τ+lam)^G.tauPower j
  let m' (j : Fin G.size) :=
    p.2^G.power j*((G.power j:ℝ)*(Real.log p.2+lam)^G.logPower j+
      (G.logPower j:ℝ)*(Real.log p.2+lam)^(G.logPower j-1))/p.2*(τ+lam)^G.tauPower j
  have hp0' : p.2≠0 := ne_of_gt hp0
  have hm (j : Fin G.size) : HasDerivAt (m j) (m' j) p.2 := by
    unfold m m'
    convert (((hasDerivAt_zpow (G.power j) p.2 (.inl hp0')).mul
      (((Real.hasDerivAt_log hp0').add_const lam).fun_pow (G.logPower j))).mul_const
      ((τ+lam)^G.tauPower j)) using 1
    rw [zpow_sub_one₀ hp0']
    field_simp
  have h3 := fun j=>fderiv_section_term (hp j).1 (hm j) (hp j).2
  have hfun : (fun p=>G.shifted lam p τ)=fun p=>∑ j,(G.angular j p.1*m j p.2) • G.analytic j p := rfl
  rw [hfun]
  refine ⟨DifferentiableAt.fun_sum fun j _=>(h3 j).1,?_,?_⟩
  · rw [fderiv_fun_sum fun j _=>(h3 j).1,sum_apply,shifted,derivAngular,eval_ofIndex,Fintype.sum_sum_type,
      ←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [(h3 j).2 (v,0)]
    simp only [m,Sum.elim_inl,Sum.elim_inr,Prod.fst,Prod.snd,zero_mul,mul_zero,zero_smul,add_zero,Prod.eta]
  · rw [fderiv_fun_sum fun j _=>(h3 j).1,sum_apply,shifted,derivEuler,eval_ofIndex,Fintype.sum_sum_type,
      Fintype.sum_sum_type,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [(h3 j).2 (0,1)]
    simp only [m,m',Sum.elim_inl,Sum.elim_inr,Prod.fst,Prod.snd,map_zero,zero_mul,zero_smul,zero_add,one_mul,
      smul_add,smul_smul,Prod.eta]
    rw [←add_assoc,←add_smul]
    congr 2
    · field_simp [hp0']
      <;> ring
    · ring

end PairEndpointExpression
end MolecularGround
