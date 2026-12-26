module
public import MolecularGround.Analysis.PairBoundedEndpoint
public import MolecularGround.Analysis.PairLaurentPrimitiveGlue
public import MolecularGround.Analysis.PairAdmissiblePrimitive
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} {T : ℝ}
namespace HasRightLogBound
variable {f g : E×ℝ→F} {M N : ℕ}

lemma mono (hf : HasRightLogBound V T f M) (h : M≤N) : HasRightLogBound V T f N :=
  fun a ha=>(hf a ha).mono h

lemma sum {ι : Type*} [Fintype ι] {f : ι→E×ℝ→F}
    (hf : ∀ i,HasRightLogBound V T (f i) M) :
    HasRightLogBound V T (fun p=>∑ i,f i p) M :=
  fun a ha=>HasLaurentLogBound.sum (fun i=>hf i a ha)

end HasRightLogBound

end MolecularGround
