module
public import MolecularGround.Analysis.PairAdmissibleAlgebra
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma IsSmoothAnalyticSectionAt.mapCLM {f : E×ℝ→F} {a : E} {t : ℝ}
    (hf : IsSmoothAnalyticSectionAt f a t) (L : F→L[ℝ]G) :
    IsSmoothAnalyticSectionAt (fun p=>L (f p)) a t := by
  obtain ⟨N,α,h,hα,hh,he⟩ := hf
  refine ⟨N,α,fun j p=>L (h j p),hα,fun j=>(L.analyticAt _).comp (hh j),?_⟩
  filter_upwards [he] with p hp
  rw [hp,map_sum]
  simp

lemma IsSmoothLaurentSectionAt.mapCLM {f : E×ℝ→F} {a : E} {q : ℤ}
    (hf : IsSmoothLaurentSectionAt f a q) (L : F→L[ℝ]G) :
    IsSmoothLaurentSectionAt (fun p=>L (f p)) a q := by
  obtain ⟨H,hH,R,hR,he⟩ := hf
  let K : JointLaurentSection E G a :=
    ⟨H.size,H.angular,H.angular_smooth,fun j p=>L (H.analytic j p),
      fun j=>(L.analyticAt _).comp (H.analytic_at j),H.power,H.logPower⟩
  refine ⟨K,hH,R,hR,fun b t hb ht htR=>?_⟩
  change L (f (b,t))=K.eval b t
  rw [he b t hb ht htR]
  unfold JointLaurentSection.eval
  rw [map_sum]
  simp [K]

lemma IsPairAdmissibleRatio.mapCLM {V : Set E} {T : ℝ} {f : E×ℝ→F} {q : ℤ}
    (hf : IsPairAdmissibleRatio V T f q) (L : F→L[ℝ]G) :
    IsPairAdmissibleRatio V T (fun p=>L (f p)) q := by
  refine ⟨fun a ha t ht=>(hf.1 a ha t ht).mapCLM L,fun a ha=>(hf.2.1 a ha).mapCLM L,fun a ha=>?_⟩
  obtain ⟨N,hN⟩ := hf.2.2 a ha
  exact ⟨N,hN.mapCLM L⟩

lemma IsPairAdmissiblePolynomial.mapCLM {V : Set E} {T : ℝ} {f : E×ℝ→ℝ→F} {q : ℤ}
    (hf : IsPairAdmissiblePolynomial V T f q) (L : F→L[ℝ]G) :
    IsPairAdmissiblePolynomial V T (fun p τ=>L (f p τ)) q := by
  obtain ⟨N,g,hg,he⟩ := hf
  refine ⟨N,fun j p=>L (g j p),fun j=>(hg j).mapCLM L,fun a ha t ht τ=>?_⟩
  change L (f (a,t) τ)=∑ j,τ^j.val • L (g j (a,t))
  rw [he a ha t ht τ,map_sum]
  simp

/-- Multiplication by a fixed complex spectral projection coefficient. -/
lemma IsPairAdmissiblePolynomial.const_mul {V : Set E} {T : ℝ} {f : E×ℝ→ℝ→ℂ} {q : ℤ}
    (hf : IsPairAdmissiblePolynomial V T f q) (z : ℂ) :
    IsPairAdmissiblePolynomial V T (fun p τ=>z*f p τ) q := by
  let L : ℂ→L[ℝ]ℂ := (z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  exact hf.mapCLM L

end MolecularGround
