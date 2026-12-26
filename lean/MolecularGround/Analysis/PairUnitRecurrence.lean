module
public import MolecularGround.Analysis.PairNormalizedCrossJet
public import MolecularGround.Analysis.PairLeadingConvergence
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

def normalizedCrossCoeff {m : ℕ} (X : Config m) (U : Config 1) (n : ℕ) : ℝ :=
  pairCrossCoeff (pairUnit X) (pairUnit U) n

lemma normalizedCrossCoeff_radialTaylorCoeff {m : ℕ} (X : Config m) (U : Config 1)
    (h : ∀ ν,pos (pairUnit X) ν≠0) (n : ℕ) :
    normalizedCrossCoeff X U n=radialTaylorCoeff ((0,0),1) pairCrossNormalizedJoint n ((X,U),0) := by
  unfold radialTaylorCoeff
  have he : (fun t : ℝ=>pairCrossNormalizedJoint (((X,U),0)+t•((0,0),1)))=
      pairCrossCoulomb (pairUnit X) (pairUnit U) := by
    funext t
    simp [pairCrossNormalizedJoint,pairCrossJoint]
  rw [he,pairCrossCoulomb_coeff (pairUnit X) (pairUnit U) h n]
  rfl

/-- The precise normalized kernel in the recurrence has geometric
angular-jet bounds on its open domain. -/
theorem normalizedCrossCoeff_angleJet_geometric {m : ℕ} (X : Config m) (U : Config 1)
    (hx : X≠0) (hu : U≠0) (h : ∀ ν,pos (pairUnit X) ν≠0)
    (w : List (Config m×Config 1)) :
    ∃ A>0,∃ B>0,∀ n,‖directionalWord w
      (fun a : Config m×Config 1=>normalizedCrossCoeff a.1 a.2 n) (X,U)‖≤A*B^n := by
  let L := pairAngleEmbed m
  let V := pairCrossNormalizedDomain m
  have hV : IsOpen V := pairCrossNormalizedDomain_open m
  have hxV : L (X,U)∈V := by
    refine ⟨hx,hu,?_⟩
    intro ν
    simpa [L,pairAngleEmbed_apply] using h ν
  have hf (a : (Config m×Config 1)×ℝ) (ha : a∈V) : AnalyticAt ℝ pairCrossNormalizedJoint a :=
    pairCrossNormalizedJoint_analyticAt ha
  obtain ⟨A,hA,B,hB,hBnd⟩ := directionalWord_radialTaylorCoeff_geometric
    hV hf hxV (w.map L) ((0,0),1)
  refine ⟨A,hA,B,hB,fun n=>?_⟩
  let g := radialTaylorCoeff ((0,0),1) (@pairCrossNormalizedJoint m) n
  have he : Set.EqOn (fun a : Config m×Config 1=>normalizedCrossCoeff a.1 a.2 n)
      (fun a=>g (L a)) (L ⁻¹' V) := by
    intro a ha
    have ha' : L a∈V := ha
    have hpos (ν : Fin m) : pos (pairUnit a.1) ν≠0 := by
      have hh := ha'.2.2 ν
      simpa [L,pairAngleEmbed_apply] using hh
    exact normalizedCrossCoeff_radialTaylorCoeff a.1 a.2 hpos n
  rw [directionalWord_congrOn (hV.preimage L.continuous) he w hxV,
    directionalWord_comp_clm hV (fun y hy=>radialTaylorCoeff_analyticAt hV hf hy _ n) L w hxV]
  exact hBnd n

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma SecondExpansion.shiftedLogPoly_unit (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) (i n : ℕ) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    {X : Config m} (hX : X∈C) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    E.shiftedLogPoly φ i n (pairUnit X) (pairUnit U)=E.shiftedLogPoly φ i n X U := by
  have hX0 := (hC.isOpenCone hm).ne_zero X hX
  have hU0 : U≠0 := hU
  apply pairLogEval_injective
  intro l₀ l
  unfold shiftedLogPoly
  rw [E.projectedLogPoly_eval φ hφ,E.projectedLogPoly_eval φ hφ]
  apply integral_congr_ae
  filter_upwards with y
  change inner ℂ (φ y) (E.doubleCoeff i n l₀ l (pairUnit X) (pairUnit U) (oneConfig y))=
    inner ℂ (φ y) (E.doubleCoeff i n l₀ l X U (oneConfig y))
  unfold pairUnit
  rw [E.doubleCoeff_outer_homogeneous i n l₀ l hX _ _ (inv_pos.2 (norm_pos_iff.2 hX0)),
      E.doubleCoeff_inner_homogeneous i n l₀ l X hU _ (inv_pos.2 (norm_pos_iff.2 hU0))]

end PairConeInitial
end MolecularGround
