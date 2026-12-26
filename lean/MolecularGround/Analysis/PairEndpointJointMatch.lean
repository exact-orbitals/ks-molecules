module
public import MolecularGround.Analysis.PairEndpointResidual
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1
variable {D d lam : ℝ}

theorem MatchesRight.constMul {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) (c : ℂ) :
    (G.constMul c).MatchesRight D d lam (fun p τ=>c*f p τ) := by
  unfold MatchesRight at hf ⊢
  filter_upwards [hf] with u hu τ
  simp only [hu τ,shifted,eval_constMul,Complex.real_smul]
  ring

theorem MatchesRight.sum {a₀ : Config m × Config 1} {ι : Type*} [Fintype ι]
    {G : ι→PairEndpointExpression 𝓐 a₀} {f : ι→𝓐×ℝ→ℝ→ℂ}
    (hf : ∀ j,(G j).MatchesRight D d lam (f j)) :
    (sum G).MatchesRight D d lam (fun p τ=>∑ j, f j p τ) := by
  unfold MatchesRight at hf ⊢
  filter_upwards [eventually_all.2 hf] with u hu τ
  simp only [hu,shifted,eval_sum,Finset.smul_sum]

theorem MatchesRight.add {a₀ : Config m × Config 1} {G H : PairEndpointExpression 𝓐 a₀}
    {f g : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) (hg : H.MatchesRight D d lam g) :
    (G.add H).MatchesRight D d lam (fun p τ=>f p τ+g p τ) := by
  unfold MatchesRight at hf hg ⊢
  filter_upwards [hf,hg] with u hu hv τ
  simp only [hu τ,hv τ,shifted,eval_add,smul_add]

theorem MatchesRight.sub {a₀ : Config m × Config 1} {G H : PairEndpointExpression 𝓐 a₀}
    {f g : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) (hg : H.MatchesRight D d lam g) :
    (G.sub H).MatchesRight D d lam (fun p τ=>f p τ-g p τ) := by
  unfold MatchesRight at hf hg ⊢
  filter_upwards [hf,hg] with u hu hv τ
  simp only [hu τ,hv τ,shifted,eval_sub,smul_sub]

theorem MatchesRight.ratioPow {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) (h : ℕ) :
    ((ratioPow (d/D) h).mul G).MatchesRight D d lam (fun p τ=>(p.2^h:ℝ) • f p τ) := by
  unfold MatchesRight at hf ⊢
  filter_upwards [hf,self_mem_nhdsWithin] with u hu hu0 τ
  have hu' : u.2≠0 := (show 0<u.2 from hu0).ne'
  simp only [hu τ,shifted,eval_mul _ _ _ hu',PairEndpointExpression.ratioPow,eval_analyticFactor,Complex.real_smul]
  ring

theorem MatchesRight.angularMul {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) (z : 𝓐→ℝ) (hz : ContDiffAt ℝ ∞ z a₀) :
    ((angularFactor z hz).mul G).MatchesRight D d lam (fun p τ=>z p.1 • f p τ) := by
  unfold MatchesRight at hf ⊢
  filter_upwards [hf,self_mem_nhdsWithin] with u hu hu0 τ
  have hu' : u.2≠0 := (show 0<u.2 from hu0).ne'
  simp only [hu τ,shifted,eval_mul _ _ _ hu',eval_angularFactor,Complex.real_smul]
  ring

def compAngle {a₀ : Config m × Config 1} {η : 𝓐→𝓐}
    (G : PairEndpointExpression 𝓐 (η a₀)) (hη : AnalyticAt ℝ η a₀) : PairEndpointExpression 𝓐 a₀ :=
  ofIndex (ι:=Fin G.size) (fun j a=>G.angular j (η a)) (fun j p=>G.analytic j (η p.1,p.2))
    G.power G.logPower G.tauPower (fun j=>(G.angular_smooth j).comp a₀ hη.contDiffAt)
    (fun j=>(G.analytic_at j).comp_of_eq ((hη.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl)

lemma eval_compAngle {a₀ : Config m × Config 1} {η : 𝓐→𝓐}
    (G : PairEndpointExpression 𝓐 (η a₀)) (hη : AnalyticAt ℝ η a₀) (a : 𝓐) (u τ l : ℝ) :
    (G.compAngle hη).eval a u τ l=G.eval (η a) u τ l := by
  rw [compAngle,eval_ofIndex]
  rfl

theorem MatchesRight.compUnit {a₀ : Config m × Config 1} (ha₀ : a₀∈pairNonparallel m)
    {G : PairEndpointExpression 𝓐 (pairUnit a₀.1,pairUnit a₀.2)}
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) :
    (G.compAngle (analyticAt_pairUnit_prod ha₀)).MatchesRight D d lam
      (fun p τ=>f ((pairUnit p.1.1,pairUnit p.1.2),p.2) τ) := by
  let η : 𝓐→𝓐 := fun a=>(pairUnit a.1,pairUnit a.2)
  have hη : AnalyticAt ℝ η a₀ := analyticAt_pairUnit_prod ha₀
  have h1 : AnalyticAt ℝ (fun p : 𝓐×ℝ=>(η p.1,p.2)) (a₀,0) :=
    (hη.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have h2 : Tendsto (fun p : 𝓐×ℝ=>(η p.1,p.2)) (𝓝[{p | 0<p.2}] (a₀,0))
      (𝓝[{p | 0<p.2}] (η a₀,0)) := by
    exact tendsto_nhdsWithin_iff.2 ⟨h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩
  have hnp : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a₀,0),p.1∈pairNonparallel m :=
    ((continuous_fst.continuousAt.eventually ((pairNonparallel_open m).mem_nhds ha₀))).filter_mono nhdsWithin_le_nhds
  unfold MatchesRight at hf ⊢
  filter_upwards [h2.eventually hf,hnp] with p hp hnp' τ
  have he := hp τ
  simp only [η,shifted,eval_compAngle,pairPhaseResidue_unit hnp'] at he ⊢
  exact he

end MolecularGround.PairEndpointExpression
