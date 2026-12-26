module
public import MolecularGround.Analysis.PairBoundedCoefficientFunctions
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An analytic change of angles alone leaves the right
endpoint logarithmic powers unchanged. -/
lemma HasLaurentLogBound.comp_analyticAt {η : E→E'} {a : E}
    {f : E'×ℝ→F} {M : ℕ}
    (hf : HasLaurentLogBound f (η a) M) (hη : AnalyticAt ℝ η a) :
    HasLaurentLogBound (fun p=>f (η p.1,p.2)) a M := by
  obtain ⟨G,hG,he⟩ := hf
  have h1 : AnalyticAt ℝ (fun p : E×ℝ=>(η p.1,p.2)) (a,0) :=
    (hη.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have h2 : Tendsto (fun p : E×ℝ=>(η p.1,p.2)) (𝓝[{p | 0<p.2}] (a,0))
      (𝓝[{p | 0<p.2}] (η a,0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa [ContinuousAt] using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact hp
  let H : JointLaurentSection E F a :=
    ⟨G.size,fun j b=>G.angular j (η b),fun j=>(G.angular_smooth j).comp a hη.contDiffAt,
      fun j p=>G.analytic j (η p.1,p.2),fun j=>(G.analytic_at j).comp_of_eq h1 (by simp),
      G.power,G.logPower⟩
  refine ⟨H,hG,?_⟩
  filter_upwards [h2.eventually he] with p hp
  exact hp

lemma HasRightLogBound.comp_analyticAt {η : E→E'} {V : Set E} {V' : Set E'}
    {T : ℝ} {f : E'×ℝ→F} {M : ℕ} (hf : HasRightLogBound V' T f M)
    (hη : ∀ a∈V,AnalyticAt ℝ η a) (hmap : Set.MapsTo η V V') :
    HasRightLogBound V T (fun p=>f (η p.1,p.2)) M :=
  fun a ha=>(hf (η a) (hmap ha)).comp_analyticAt (hη a ha)

end MolecularGround
