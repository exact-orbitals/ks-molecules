module
public import MolecularGround.Analysis.PairAdmissibleSource
public import MolecularGround.Analysis.PairAllProjectedContinuation

/-!
# The continuation of every order

The projected source of order `i` is the expansion of an admissible function if the projections of
all lower orders are. With the induction over the orders, every projected coefficient is the
expansion of an admissible function.
-/

open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial

variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The source rule: the lower orders give the source. -/
theorem SecondExpansion.projectedSourceContinuation (E : SecondExpansion B W slow)
    (hD : 0 < D) (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels)
    (inverse : ReducedInverse) (i : ℕ)
    (hlower : ∀ k < i, ∀ φ : R3 → ℂ, MemLp φ 2 volume → E.HasProjectedContinuation φ k)
    (φ : R3 → ℂ) (hφ : MemLp φ 2 volume) : E.HasProjectedSourceContinuation φ i := by
  have hS : IsOpen (C ×ˢ ({0}ᶜ : Set (Config 1))) := hC.isOpen.prod isOpen_compl_singleton
  obtain ⟨t, ht, h⟩ := E.exists_coordinateLogExpansion hC hm levels inverse
  choose K w hw hcoord using h
  have hw' (k : ℕ) (a : Fin (K k)) := (hw k a).memLp ht.le
  have hgrowth (k : ℕ) (a : Fin (K k)) := E.allOrderGrowth hD.ne' hC hm levels inverse k _ (hw' k a)
  choose! F hF hFs using fun k (a : Fin (K k)) (hk : k < i) => hlower k hk _ (hw' k a)
  obtain ⟨G, hG, hGs⟩ := E.exists_admissible_source hD hC hm i K w hcoord ht hw hφ F
    (fun k hk a => hF k a hk) fun k hk a => by
      obtain ⟨J, _, hJ, hg⟩ := hgrowth k a
      exact ⟨⟨J, fun n x hx => hJ n x hx.1⟩, fun x hx => ⟨hg x hx.1 [], hFs k a hk x hx⟩⟩
  obtain ⟨g, hg, hge⟩ := (E.shiftedLower_growth_representation hC hm K w hcoord ht hw i
    fun k _ a => hgrowth k a).project hS (half_pos ht).le _ hφ.neg
  have hge' (n : ℕ) (l₀ l : ℝ) (a : Config m × Config 1) (ha : a ∈ C ×ˢ ({0}ᶜ : Set (Config 1))) :
      pairLogEval l₀ l (g n a) = -(∫ y, inner ℂ (φ y)
        (E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y))) := by
    rw [hge n l₀ l a ha, ← integral_neg]
    simp only [Pi.neg_apply, inner_neg_left]
  exact ⟨G, hG, g, hge', fun a ha => ((hGs g hg hge').2 a ha).2⟩

/-- Every projected coefficient is the expansion of an admissible function. -/
theorem SecondExpansion.allProjectedContinuation (E : SecondExpansion B W slow) (hD : 0 < D)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse)
    (i : ℕ) (φ : R3 → ℂ) (hφ : MemLp φ 2 volume) : E.HasProjectedContinuation φ i :=
  E.allProjectedContinuation_of_sourceRule hD hC hm levels inverse
    (E.projectedSourceContinuation hD hC hm levels inverse) i φ hφ

end PairConeInitial
end MolecularGround
