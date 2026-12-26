module
public import MolecularGround.Analysis.PairTauCorrection
public import MolecularGround.Analysis.PairPolynomialPrimitive
public import MolecularGround.Analysis.PairPrimitiveFactors
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
open Polynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {T : ℝ}

/-- A smooth complex angular integration constant belongs to the
admissible class, with zero lower Laurent power at both endpoints. -/
lemma pairAngularConstant_admissible (hV : IsOpen V) (hT : 0<T) (f : E→ℂ)
    (hf : ContDiffOn ℝ ∞ f V) :
    IsPairAdmissibleRatio V T (fun p=>f p.1) 0 := by
  have hr : ContDiffOn ℝ ∞ (fun a=>(f a).re) V := Complex.reCLM.contDiff.comp_contDiffOn hf
  have hi : ContDiffOn ℝ ∞ (fun a=>(f a).im) V := Complex.imCLM.contDiff.comp_contDiffOn hf
  have h1 : IsPairAdmissibleRatio V T (fun _ : E×ℝ=>(1:ℂ)) 0 :=
    .of_analyticAt hT fun _ _ _ _=>analyticAt_const
  have h2 : IsPairAdmissibleRatio V T (fun _ : E×ℝ=>Complex.I) 0 :=
    .of_analyticAt hT fun _ _ _ _=>analyticAt_const
  have h := ((IsPairAdmissibleRatio.of_contDiffOn hV hT hr).smul h1).add
    ((IsPairAdmissibleRatio.of_contDiffOn hV hT hi).smul h2)
  have he : (fun p : E×ℝ=>(f p.1).re • (1:ℂ)+(f p.1).im • Complex.I)=fun p=>f p.1 := by
    funext p
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im (f p.1)
  simpa only [zero_add,he] using h

lemma pairAdmissiblePolynomial_fixedTau {f : E×ℝ→ℝ→ℂ} {pmin : ℤ}
    (hV : IsOpen V) (hT : 0<T) (hf : IsPairAdmissiblePolynomial V T f pmin) (τ : ℝ) :
    ∀ a∈V,IsSmoothLaurentSectionAt (fun p=>f p τ) a pmin := by
  obtain ⟨K,g,hg,he⟩ := hf
  intro a ha
  have h := IsSmoothLaurentSectionAt.sum
    (fun j : Fin (K+1)=>((hg j).const_smul (τ^j.val)).2.1 a ha)
  refine h.congr ?_
  have hnear : ∀ᶠ p : E×ℝ in 𝓝 (a,0),p.1∈V ∧ p.2<T :=
    (continuous_fst.continuousAt.eventually (hV.mem_nhds ha)).and
      (continuous_snd.continuousAt.eventually (Iio_mem_nhds hT))
  filter_upwards [nhdsWithin_le_nhds hnear,self_mem_nhdsWithin] with p hp hp0
  exact he p.1 hp.1 p.2 ⟨hp0,hp.2⟩ τ

/-- One fixed degree works at all angles and every interior ratio. -/
theorem pairAdmissiblePolynomial_tauPolynomial {f : E×ℝ→ℝ→ℂ} {pmin : ℤ}
    (hf : IsPairAdmissiblePolynomial V T f pmin) :
    ∃ K : ℕ,∀ a∈V,∀ t∈Set.Ioo 0 T,∃ p : Polynomial ℂ,p.natDegree≤K ∧
      ∀ τ : ℝ,f (a,t) τ=p.eval (τ:ℂ) := by
  obtain ⟨K,g,hg,he⟩ := hf
  refine ⟨K,fun a ha t ht=>?_⟩
  let p : Polynomial ℂ := ∑ j : Fin (K+1),Polynomial.C (g j (a,t))*Polynomial.X^j.val
  refine ⟨p,?_,fun τ=>?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt)
  · rw [he a ha t ht τ]
    change _ = (Polynomial.evalRingHom (τ:ℂ)) p
    dsimp only [p]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = Polynomial.eval (τ:ℂ) _
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Complex.real_smul,Complex.ofReal_pow]
    ring

end MolecularGround
