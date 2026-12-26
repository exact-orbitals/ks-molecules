module
public import MolecularGround.Analysis.WordLeibniz
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f g : EuclideanSpace ℝ ι → ℂ}

lemma partialWord_laplacian (hf : ContDiff ℝ ∞ f) (w : List ι) :
    partialWord w (Δ f) = Δ (partialWord w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [partialWord,ih,partialDeriv_laplacian (contDiff_partialWord hf w)]
    rfl

lemma partialWord_eqOn {S : Set (EuclideanSpace ℝ ι)} (hS : IsOpen S)
    (h : Set.EqOn f g S) (w : List ι) :
    Set.EqOn (partialWord w f) (partialWord w g) S := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    intro x hx
    have he : partialWord w f =ᶠ[𝓝 x] partialWord w g := by
      filter_upwards [hS.mem_nhds hx] with y hy using ih hy
    simp only [partialWord,partialDeriv]
    rw [he.fderiv_eq]

lemma partialWord_equation {S : Set (EuclideanSpace ℝ ι)} (hS : IsOpen S)
    {W : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f) (hW : ContDiff ℝ ∞ W)
    (heq : Set.EqOn (Δ f) (fun x => W x*f x) S) (w : List ι) :
    Set.EqOn (Δ (partialWord w f))
      ((splitWord w).map (fun p x => partialWord p.1 W x * partialWord p.2 f x)).sum S := by
  have h := partialWord_eqOn hS heq w
  rw [partialWord_laplacian hf,partialWord_mul hW hf] at h
  exact h

end MolecularGround
