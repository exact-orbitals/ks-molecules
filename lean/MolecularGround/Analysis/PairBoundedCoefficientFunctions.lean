module
public import MolecularGround.Analysis.PairBoundedPolynomialAlgebra
public import MolecularGround.Analysis.PairPolynomialPrimitive
public import MolecularGround.Analysis.PairAdmissibleLinearMap
public import MolecularGround.Analysis.PairCharacteristicEvaluation
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Set E} {T : ℝ}

lemma HasLaurentLogBound.mapCLM {f : E×ℝ→F} {a₀ : E} {M : ℕ}
    (hf : HasLaurentLogBound f a₀ M) (L : F→L[ℝ]G) :
    HasLaurentLogBound (fun p=>L (f p)) a₀ M := by
  obtain ⟨H,hH,he⟩ := hf
  let K : JointLaurentSection E G a₀ :=
    ⟨H.size,H.angular,H.angular_smooth,fun j p=>L (H.analytic j p),
      fun j=>(L.analyticAt _).comp (H.analytic_at j),H.power,H.logPower⟩
  refine ⟨K,hH,?_⟩
  filter_upwards [he] with p hp
  change L (f p)=K.eval p.1 p.2
  rw [hp]
  unfold JointLaurentSection.eval
  rw [map_sum]
  simp [K]

lemma HasRightLogBound.mapCLM {f : E×ℝ→F} {M : ℕ}
    (hf : HasRightLogBound V T f M) (L : F→L[ℝ]G) :
    HasRightLogBound V T (fun p=>L (f p)) M :=
  fun a ha=>(hf a ha).mapCLM L

namespace IsPairBoundedAdmissiblePolynomial
lemma mapCLM {f : E×ℝ→ℝ→F} {q : ℤ}
    (hf : IsPairBoundedAdmissiblePolynomial V T f q) (L : F→L[ℝ]G) :
    IsPairBoundedAdmissiblePolynomial V T (fun p τ=>L (f p τ)) q := by
  obtain ⟨N,M,g,hg,he⟩ := hf
  refine ⟨N,M,fun j p=>L (g j p),fun j=>⟨(hg j).1.mapCLM L,(hg j).2.mapCLM L⟩,fun a ha t ht τ=>?_⟩
  change L (f (a,t) τ)=∑ j,τ^j.val • L (g j (a,t))
  rw [he a ha t ht τ,map_sum]
  simp

lemma const_mul {f : E×ℝ→ℝ→ℂ} {q : ℤ}
    (hf : IsPairBoundedAdmissiblePolynomial V T f q) (z : ℂ) :
    IsPairBoundedAdmissiblePolynomial V T (fun p τ=>z*f p τ) q := by
  let L : ℂ→L[ℝ]ℂ := (z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  exact hf.mapCLM L

end IsPairBoundedAdmissiblePolynomial

end MolecularGround
