module
public import MolecularGround.Analysis.PairEndpointDirectionalShift
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

lemma pairDirectional_congr_nhds {f g : 𝓐×ℝ→ℝ→ℂ} {p : 𝓐×ℝ}
    (he : ∀ᶠ q in 𝓝 p,∀ τ,f q τ=g q τ) (D d : ℝ) (v : 𝓐) (τ : ℝ) :
    pairDirectional D d f v p τ=pairDirectional D d g v p τ := by
  have hx : (fun b=>f (b,p.2) τ)=ᶠ[𝓝 p.1] (fun b=>g (b,p.2) τ) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually he).mono fun b hb=>hb τ
  have hy : (fun t=>f (p.1,t) τ)=ᶠ[𝓝 p.2] (fun t=>g (p.1,t) τ) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually he).mono fun t ht=>ht τ
  have hz : f p=g p := funext he.self_of_nhds
  unfold pairDirectional pairReducedAngular pairReducedRatio
  rw [hx.fderiv_eq,hy.deriv_eq,hz]

lemma pairTransport_congr_nhds {f g : 𝓐×ℝ→ℝ→ℂ} {p : 𝓐×ℝ}
    (he : ∀ᶠ q in 𝓝 p,∀ τ,f q τ=g q τ) (D d : ℝ) (r i : ℕ) (τ : ℝ) :
    pairTransport D d r i f p τ=pairTransport D d r i g p τ := by
  have hy : (fun t=>f (p.1,t) τ)=ᶠ[𝓝 p.2] (fun t=>g (p.1,t) τ) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually he).mono fun t ht=>ht τ
  unfold pairTransport
  rw [hy.deriv_eq,he.self_of_nhds τ]

namespace PairEndpointExpression
variable {a₀ : Config m × Config 1}

/-- An admissible function matches the right chart after the
two-log translation, with the angular-dependent fractional factor
included. Equality is joint in the angles and ratio and for all τ. -/
def MatchesRight {a₀ : Config m × Config 1} (G : PairEndpointExpression (Config m × Config 1) a₀) (D d lam : ℝ)
    (f : 𝓐×ℝ→ℝ→ℂ) : Prop :=
  ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0),∀ τ,
    f (p.1,d/D*(1-p.2)) τ=Real.exp (lam*pairPhaseResidue D d p.1) • G.shifted lam p τ

theorem MatchesRight.eventually_nhds {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀}
    {D d lam : ℝ} (hD : 0<D) (hd : 0<d) {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) :
    ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0),
      ∀ᶠ q in 𝓝 (p.1,d/D*(1-p.2)),∀ τ,
        f q τ=Real.exp (lam*pairPhaseResidue D d q.1) • G.shifted lam (q.1,1-q.2/(d/D)) τ := by
  have hW : IsOpen {p : 𝓐×ℝ | 0<p.2} := isOpen_lt continuous_const continuous_snd
  unfold MatchesRight at hf
  filter_upwards [eventually_eventually_nhdsWithin.2 hf,self_mem_nhdsWithin] with p hp hp0
  rw [hW.nhdsWithin_eq hp0] at hp
  let T := d/D
  have hT : T≠0 := (div_pos hd hD).ne'
  let b : 𝓐×ℝ→𝓐×ℝ := fun q=>(q.1,1-q.2/T)
  have hB : b (p.1,T*(1-p.2))=p := by
    dsimp [b]
    rw [show 1-T*(1-p.2)/T=p.2 by field_simp; ring]
  have hb : Continuous b := continuous_fst.prodMk (continuous_const.sub (continuous_snd.div_const _))
  have hbt : Tendsto b (𝓝 (p.1,T*(1-p.2))) (𝓝 p) := by
    have hh : Tendsto b (𝓝 (p.1,T*(1-p.2))) (𝓝 (b (p.1,T*(1-p.2)))) := hb.continuousAt
    rwa [hB] at hh
  filter_upwards [hbt.eventually hp] with q hq τ
  have he := hq τ
  dsimp [b] at he
  rw [show T*(1-(1-q.2/T))=q.2 by field_simp; ring] at he
  exact he

theorem MatchesRight.directional {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀} {D d lam : ℝ}
    (hD : 0<D) (hd : 0<d) (ha : a₀∈pairNonparallel m) (v : 𝓐)
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) :
    (G.directionalExpr D d ha v).MatchesRight D d lam (pairDirectional D d f v) := by
  unfold MatchesRight
  filter_upwards [hf.eventually_nhds hD hd,G.directionalExpr_shifted hD hd ha v] with p hp h τ
  exact (pairDirectional_congr_nhds hp D d v τ).trans (h τ lam)

theorem MatchesRight.transport {a₀ : Config m × Config 1} {G : PairEndpointExpression 𝓐 a₀} {D d lam : ℝ}
    (hD : 0<D) (hd : 0<d) (ha : a₀∈pairNonparallel m) (r i : ℕ)
    {f : 𝓐×ℝ→ℝ→ℂ} (hf : G.MatchesRight D d lam f) :
    (G.transportExpr D d r i ha).MatchesRight D d lam (pairTransport D d r i f) := by
  unfold MatchesRight
  filter_upwards [hf.eventually_nhds hD hd,G.transportExpr_shifted hD hd r i ha] with p hp h τ
  exact (pairTransport_congr_nhds hp D d r i τ).trans (h τ lam)

end PairEndpointExpression
end MolecularGround
