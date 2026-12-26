module
public import MolecularGround.Analysis.PairPrimitivePolynomial
public import MolecularGround.Analysis.PairPrimitiveEquation
open Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- Solve the inhomogeneous scalar transport at one order.
The lower-order source must already have an admissible continuation
and the quotient derivative identity must be established.
The output matches the germ, with zero lower Laurent power,
uniform in the free characteristic logarithm. -/
theorem exists_pairAdmissiblePrimitiveMatch {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) {V : Set (Config m×Config 1)} (hV : IsOpen V)
    (hnp : V⊆pairNonparallel m) (c : ℕ → Config m×Config 1→PairLogPolynomial)
    (K : ℕ) (hcS : ∀ n,PairLogSmooth V (c n))
    (hcK : ∀ n a,a∈V → (c n a).totalDegree≤K)
    (hcG : ∀ a∈V,PairGeometric (fun n=>c n a))
    (G : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (hG : IsPairAdmissiblePolynomial V (d/D) G 0)
    (hder : ∀ a∈V,∀ τ : ℝ,∃ R>0,∀ t,0<t → t<R →
      HasDerivAt (fun s=>pairCharacteristicSum D d τ (fun n=>c n a) s/
        (pairPhysicalFactor D d j i a s:ℂ))
      (pairReducedPrimitiveWeight D d j i (a,t) • G (a,t) τ) t) :
    ∃ F : (Config m×Config 1)×ℝ→ℝ→ℂ,
      IsPairAdmissiblePolynomial V (d/D) F 0 ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) • F (a,t) τ =
          pairCharacteristicSum D d τ (fun n=>c n a) t := by
  let T := d/D
  have hT : 0<T := div_pos hd hD
  let B : (Config m×Config 1)×ℝ→ℝ→ℂ := fun p τ=>
    pairCharacteristicSum D d τ (fun n=>c n p.1) p.2/(pairPhysicalFactor D d j i p.1 p.2:ℂ)
  let W : (Config m×Config 1)×ℝ→ℝ→ℂ := fun p τ=>pairReducedPrimitiveWeight D d j i p • G p τ
  have hW : IsPairAdmissiblePolynomial V T W (-(i+1:ℕ):ℤ) := by
    simpa only [add_zero,W] using
      (IsPairAdmissiblePolynomial.of_ratio (pairReducedPrimitiveWeight_admissible hD hd j i hnp)).smul hG
  obtain ⟨P,hP,hPd⟩ := pairAdmissiblePolynomial_primitive hV hT W _ hW
  have hP' : IsPairAdmissiblePolynomial V T P (-(i:ℤ)) := by
    -- Keep the exact left Laurent exponent: primitive raises the lower power by one.
    have h' : min ((-(i+1:ℕ):ℤ)+1) 0=-(i:ℤ) := by omega
    rwa [h'] at hP
  have hcorr (τ : ℝ) : ∃ k : Config m×Config 1→ℂ,ContDiffOn ℝ ∞ k V ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → B (a,t) τ=P (a,t) τ+k a := by
    obtain ⟨L,hL,hLs,hLe⟩ := exists_pairQuotientFamily hD hd j i τ hV hnp c K hcS hcK hcG
    have hmatch (a : Config m×Config 1) (ha : a∈V) :
        ∃ R>0,∀ t,0<t → t<R → HasDerivAt (fun s=>P (a,s) τ) ((L a).derivativeSeries.eval t) t := by
      obtain ⟨R,hR,hLea⟩ := hLe a ha
      obtain ⟨S,hS,hLd⟩ := (L a).exists_germ_derivative
      obtain ⟨U,hU,hBd⟩ := hder a ha τ
      refine ⟨min R (min S (min U T)),lt_min hR (lt_min hS (lt_min hU hT)),fun t ht ht' =>?_⟩
      have htR := ht'.trans_le (min_le_left _ _)
      have htS := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have htU := ht'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have htT := ht'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have he : (L a).eval =ᶠ[𝓝 t] (fun s=>B (a,s) τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t∈Set.Ioo 0 R from ⟨ht,htR⟩)] with s hs
        exact hLea s hs.1 hs.2
      have hh := ((hLd t ⟨ht,htS⟩).congr_of_eventuallyEq he.symm).unique (hBd t ht htU)
      rw [hh]
      exact (hPd a ha t ⟨ht,htT⟩ τ).1
    obtain ⟨k,hks,hke⟩ := exists_globalPrimitiveCorrection hV
      (pairAdmissiblePolynomial_fixedTau hV hT hP' τ) L (fun a _=>(hL a).1) hLs hmatch
    refine ⟨k,hks,fun a ha=>?_⟩
    obtain ⟨R,hR,he⟩ := hke a ha
    obtain ⟨S,hS,hl⟩ := hLe a ha
    exact ⟨min R S,lt_min hR hS,fun t ht ht' =>
      (hl t ht (ht'.trans_le (min_le_right _ _))).symm.trans (he t ht (ht'.trans_le (min_le_left _ _)))⟩
  obtain ⟨J,hJP⟩ := pairAdmissiblePolynomial_tauPolynomial hP'
  obtain ⟨g,hgs,hge⟩ := exists_tauGridCorrection B P (2*K) J
    (fun a ha=>exists_quotientTauPolynomial D d j i a (fun n=>c n a) K (fun n=>hcK n a ha) (hcG a ha))
    (fun a ha=>⟨T,hT,fun t ht htT=>hJP a ha t ⟨ht,htT⟩⟩) hcorr
  let C : (Config m×Config 1)×ℝ→ℝ→ℂ := fun p τ=>∑ k,τ^k.val • g k p.1
  have hC : IsPairAdmissiblePolynomial V T C 0 :=
    IsPairAdmissiblePolynomial.of_fintype (n:=fun k : Fin (max (2*K) J+1)=>k.val)
      (fun k=>pairAngularConstant_admissible hV hT _ (hgs k)) (fun _ _ _ _ _=>rfl)
  have hPC : IsPairAdmissiblePolynomial V T (fun p τ=>P p τ+C p τ) (-(i:ℤ)) :=
    hP'.add (hC.mono (by omega))
  let F := fun p τ=>pairReducedFactor D d j i p • (P p τ+C p τ)
  have hF : IsPairAdmissiblePolynomial V T F 0 := by
    have h := (IsPairAdmissiblePolynomial.of_ratio (pairReducedFactor_admissible hD hd j i hnp)).smul hPC
    simpa only [add_neg_cancel,F] using h
  refine ⟨F,hF,fun a ha=>?_⟩
  obtain ⟨R,hR,he⟩ := hge a ha
  refine ⟨min R T,lt_min hR hT,fun t ht ht' τ=>?_⟩
  have hB := he t ht (ht'.trans_le (min_le_left _ _)) τ
  have htT : t<T := ht'.trans_le (min_le_right _ _)
  have hh := pairReducedFactor_physical hD hd j i a htT
  have hFn := (pairPhysicalFactor_pos hD hd j i a ht htT).ne'
  change Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) •
    (pairReducedFactor D d j i (a,t) • (P (a,t) τ+C (a,t) τ))=_
  rw [show P (a,t) τ+C (a,t) τ=B (a,t) τ from hB.symm,smul_smul,mul_comm,←hh]
  unfold B
  rw [Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.2 hFn]
end MolecularGround
