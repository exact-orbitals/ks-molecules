module
public import MolecularGround.Analysis.PairEndpointFixedZero
open Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1
variable {D d lam : ℝ}

/-- Matching at a fixed angular direction, sufficient for the scalar
weak residual after the joint derivatives have been taken. -/
def MatchesFixed {a₀ : Config m × Config 1} (G : PairEndpointExpression 𝓐 a₀) (D d lam : ℝ)
    (f : ℝ→ℝ→ℂ) : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ),∀ τ,
    f (d/D*(1-u)) τ=Real.exp (lam*pairPhaseResidue D d a₀) • G.shifted lam (a₀,u) τ

theorem MatchesRight.fixed {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) :
    G.MatchesFixed D d lam (fun t τ=>f (a₀,t) τ) := by
  have h : Tendsto (fun u : ℝ=>(a₀,u)) (𝓝[>] (0:ℝ)) (𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0)) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨((continuous_const.prodMk continuous_id).continuousAt.tendsto (x:=0)).mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  exact h.eventually hf

theorem MatchesFixed.constMul {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : ℝ→ℝ→ℂ} (hf : G.MatchesFixed D d lam f) (c : ℂ) :
    (G.constMul c).MatchesFixed D d lam (fun t τ=>c*f t τ) := by
  unfold MatchesFixed at hf ⊢
  filter_upwards [hf] with u hu τ
  simp only [hu τ,shifted,eval_constMul,Complex.real_smul]
  ring

theorem MatchesFixed.sum {a₀ : Config m × Config 1} {ι : Type*} [Fintype ι]
    {G : ι→PairEndpointExpression 𝓐 a₀} {f : ι→ℝ→ℝ→ℂ}
    (hf : ∀ j,(G j).MatchesFixed D d lam (f j)) :
    (sum G).MatchesFixed D d lam (fun t τ=>∑ j, f j t τ) := by
  unfold MatchesFixed at hf ⊢
  filter_upwards [eventually_all.2 hf] with u hu τ
  simp only [hu,shifted,eval_sum,Finset.smul_sum]

theorem MatchesFixed.add {a₀ : Config m × Config 1} {G H : PairEndpointExpression 𝓐 a₀}
    {f g : ℝ→ℝ→ℂ} (hf : G.MatchesFixed D d lam f) (hg : H.MatchesFixed D d lam g) :
    (G.add H).MatchesFixed D d lam (fun t τ=>f t τ+g t τ) := by
  unfold MatchesFixed at hf hg ⊢
  filter_upwards [hf,hg] with u hu hv τ
  simp only [hu τ,hv τ,shifted,eval_add,smul_add]

def ratioPow {a₀ : Config m × Config 1} (T : ℝ) (h : ℕ) : PairEndpointExpression 𝓐 a₀ :=
  analyticFactor (fun p=>((T*(1-p.2))^h:ℝ)) (by
    exact (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_const.mul (analyticAt_const.sub analyticAt_snd)).pow h))

theorem MatchesFixed.ratioPow {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f : ℝ→ℝ→ℂ} (hf : G.MatchesFixed D d lam f) (h : ℕ) :
    ((ratioPow (d/D) h).mul G).MatchesFixed D d lam (fun t τ=>(t^h:ℝ) • f t τ) := by
  unfold MatchesFixed at hf ⊢
  filter_upwards [hf,self_mem_nhdsWithin] with u hu hu0 τ
  have hu' : u≠0 := (show 0<u from hu0).ne'
  simp only [hu τ,shifted,eval_mul _ _ _ hu',PairEndpointExpression.ratioPow,eval_analyticFactor,Complex.real_smul]
  ring

theorem MatchesFixed.shift_zero {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {f g : ℝ→ℝ→ℂ} (h₀ : G.MatchesFixed D d 0 f) (hshift : G.MatchesFixed D d lam g)
    (hz : ∀ᶠ u in 𝓝[>] (0:ℝ),∀ τ,f (d/D*(1-u)) τ=0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),∀ τ,g (d/D*(1-u)) τ=0 := by
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ),∀ τ,G.eval a₀ u τ (Real.log u)=0 := by
    unfold MatchesFixed at h₀
    filter_upwards [h₀,hz] with u h1 h2 τ
    simpa [h2 τ,shifted] using (h1 τ).symm
  obtain ⟨R,hR,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 he
  obtain ⟨S,hS,hs⟩ := G.zero_fixed_direction ⟨R,hR,fun u hu huR=>h ⟨hu,huR⟩⟩
  unfold MatchesFixed at hshift
  filter_upwards [hshift,Ioo_mem_nhdsGT hS] with u hu hur τ
  rw [hu τ,shifted,hs u hur.1 hur.2,smul_zero]

end MolecularGround.PairEndpointExpression
