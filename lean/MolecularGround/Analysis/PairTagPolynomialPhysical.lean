module
public import MolecularGround.Analysis.PairTagPolynomialEval
open Filter Topology MvPolynomial
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact normalized physical tag operator equals its multiplicative
multipole part and, at p=2 only, the polynomial differential part.
This is the bridge needed for lower-source growth. -/
theorem normalizedHigherTag_eval_poly_affine {k qN : ℕ} {S : Set E} (hS : IsOpen S)
    (K : ℕ) (c : ℕ→E→PairLogPolynomial) (n : ℕ)
    (hc : PairLogSmooth S (c n)) (hK : ∀ x∈S,(c n x).totalDegree≤K)
    (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (hγ : ContDiffOn ℝ ∞ γ S) (hz : ContDiffOn ℝ ∞ z S)
    (T : Config k→L[ℝ]E) (base : E) (Y : Config k)
    (hY : base+T Y∈S) (hYn : ‖Y‖=1)
    (hlog : ∀ V,base+T V∈S → z (base+T V)=Real.log ‖V‖)
    (l₀ l : ℝ) (mol : Molecule) (p : ℕ) (y : Fin qN→R3) (J : ℤ) (hJ : (J:ℝ)=j n) :
    normalizedHigherTag mol p y (fun V=>γ (base+T V)) J (if q=0 then l₀ else l)
      (fun r V=>pairLogEval (if q=0 then r else l₀) (if q=1 then r else l) (c n (base+T V))) Y =
      (mol.tagMultipole (p-1) Y y:ℂ)*pairLogEval l₀ l (c n (base+T Y))+
      if p=2 then pairLogEval l₀ l (pairTagDifferentialPoly
        (fun a : Fin k×Fin 3=>T (EuclideanSpace.single a 1)) K c q j γ z n (base+T Y)) else 0 := by
  let b := fun V : Config k=>pairLogEval (l₀+if q=0 then Real.log ‖V‖ else 0)
    (l+if q=1 then Real.log ‖V‖ else 0) (c n (base+T V))
  let g := fun V : Config k=>seriesLogAmplitude (fun Z=>γ (base+T Z)) (j n)
    (if q=0 then l₀ else l) V
  have hopen : IsOpen ((fun V : Config k=>base+T V) ⁻¹' S) :=
    hS.preimage (continuous_const.add T.continuous)
  have hmap : ContDiff ℝ ∞ (fun V : Config k=>base+T V) :=
    contDiff_const.add T.contDiff
  have hB' := pairFamilyTranslate_growth hS K (PairFamilyGrowth.fixed hS _ K hc hK) q hz
  obtain ⟨B,hBs,hBK,_⟩ := hB'
  have hb0 : ContDiffOn ℝ ∞ (fun V : Config k=>pairLogEval l₀ l
      (pairFamilyTranslate K c q z n (base+T V))) ((fun V : Config k=>base+T V) ⁻¹' S) := by
    exact (pairLogEval_smooth_parameters B _ (hBs n) (hBK n) (fun _=>l₀) (fun _=>l)
      contDiffOn_const contDiffOn_const).comp hmap.contDiffOn (fun V hV=>hV)
  have hb : ContDiffOn ℝ ∞ b ((fun V : Config k=>base+T V) ⁻¹' S) := by
    refine hb0.congr ?_
    intro V hV
    change b V=pairLogEval l₀ l (pairFamilyTranslate K c q z n (base+T V))
    rw [pairFamilyTranslate_eval K c q z n _ (hK _ hV),hlog V hV]
  have hD := pairTagDifferentialPoly_eval_affine hS K c n hc hK q j γ z hγ hz T base Y hY hYn hlog l₀ l
  change pairLogEval l₀ l (pairTagDifferentialPoly
      (fun a : Fin k×Fin 3=>T (EuclideanSpace.single a 1)) K c q j γ z n (base+T Y)) =
      -(1/2:ℂ)*∑ a : Fin k×Fin 3,
        (partialDeriv a (partialDeriv a b) Y+
          2*((partialDeriv a g Y:ℝ):ℂ)*partialDeriv a b Y+
          (((partialDeriv a (partialDeriv a g) Y:ℝ):ℂ)+((partialDeriv a g Y:ℝ):ℂ)^2)*
            pairLogEval l₀ l (c n (base+T Y))) at hD
  let z0 := if q=0 then l₀ else l
  have he1 : (fun V=>pairLogEval
      (if q=0 then z0+Real.log ‖V‖ else l₀)
      (if q=1 then z0+Real.log ‖V‖ else l) (c n (base+T V)))=b := by
    funext V
    fin_cases q <;> simp [b,z0]
  have he2 : pairLogEval (if q=0 then z0 else l₀) (if q=1 then z0 else l) (c n (base+T Y))=
    pairLogEval l₀ l (c n (base+T Y)) := by
    fin_cases q <;> simp [z0]
  unfold normalizedHigherTag
  change mol.tagMultipole (p-1) Y y •
      pairLogEval (if q=0 then z0 else l₀) (if q=1 then z0 else l) (c n (base+T Y)) - _=_
  rw [he2]
  have hgEq : seriesLogAmplitude (fun Z=>γ (base+T Z)) (J:ℝ) z0 = g := by
    rw [hJ]
  rw [hgEq,he1]
  by_cases hp : p=2
  · simp only [if_pos hp,hD,Complex.real_smul,laplacian_eq_sum_partialDeriv_at
      (hb.contDiffAt (hopen.mem_nhds hY)),←Finset.sum_add_distrib]
    simp only [z0] at he2
    simp only [he2,sub_eq_add_neg,←neg_mul]
    push_cast
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    push_cast
    ring
  · simp [hp,Complex.real_smul]

end MolecularGround
