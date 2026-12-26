module
public import MolecularGround.Analysis.PairCoordinateTag
public import MolecularGround.Analysis.PairCoordinateSmooth
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

set_option maxHeartbeats 1500000 in
/-- Decompose the lower-order source into fixed spectator
coordinates acted on only by explicit normalized scalar tag operators.
The same basis is valid for the entire first-index series; the a.e.
equality uses a common null set before differentiating. -/
theorem SecondExpansion.shiftedLower_coordinates (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1  ≤  m)
    (K : ℕ → ℕ) (w : ∀ k,Fin (K k) → R3 → ℂ)
    (hcoord : ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1))  → 
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w k a) k n X U) • w k a y)
    (i n : ℕ) (l₀ l : ℝ) {X : Config m} {U : Config 1}
    (hX : X∈C) (hU : U∈({0}ᶜ:Set (Config 1))) (hXn : ‖X‖=1) (hUn : ‖U‖=1) :
    ∀ᵐ y : R3, E.shiftedLower i n l₀ l X U (oneConfig y)=
      (∑ k∈Finset.range i,∑ a : Fin (K k),
        normalizedHigherTag mol (i+1-k) (pos (oneConfig y)) (tagExponent mol 1 slow.rate)
          ((n:ℤ)-(k:ℤ)) l₀
          (fun z V=>pairLogEval z l (E.shiftedLogPoly (w k a) k n X V)) U * w k a y) +
      (∑ a∈Finset.range i, if a+2 ≤ n then
        ∑ b : Fin (K (i-1-a)),
          normalizedHigherTag mol (a+2) (pos (oneConfig y)) (tagExponent mol 2 D)
            (-((slow.index+n-(a+2):ℕ):ℤ)) l
            (fun z Y=>pairLogEval l₀ z (E.shiftedLogPoly (w (i-1-a) b) (i-1-a)
               (n-(a+2)) Y U)) X*w (i-1-a) b y else 0) := by
  have hall : ∀ᵐ y : R3, ∀ k n l₀ l X U,U∈({0}ᶜ:Set (Config 1))  → 
      E.doubleCoeff k n l₀ l X U (oneConfig y) =
        ∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w k a) k n X U) • w k a y := by
    exact ae_all_iff.2 fun k=>ae_all_iff.2 fun n=>
      E.coordinateLogExpansion_commonAE k n (w k) (hcoord k n)
  have hp := oneConfig.measurePreserving.quasiMeasurePreserving.ae
    (E.shiftedLower_normalized hC hm i n l₀ l hXn hUn hX hU)
  filter_upwards [hall,hp] with y hy hy'
  rw [hy']
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    apply normalizedHigherTag_coordinate_sum mol slow.rate _ (by omega) _
      (isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide))
      _ _ _ _ _ hU hUn
    · intro z V hV
      simpa only [smul_eq_mul] using hy k n z l X V hV
    · intro a
      exact E.shiftedLogPoly_inner_logShift_smooth (w k a) k n X l₀ l
  · apply Finset.sum_congr rfl
    intro a ha
    by_cases hn : a+2 ≤ n
    · simp only [if_pos hn]
      apply normalizedHigherTag_coordinate_sum mol D _ (by omega) _
        (isConeExponent_tagExponent mol 2 D hC hm) _ _ _ _ _ hX hXn
      · intro z Y hY
        simpa only [smul_eq_mul] using hy (i-1-a) (n-(a+2)) l₀ z Y U hU
      · intro b
        exact E.shiftedLogPoly_outer_logShift_smooth hC hm (w (i-1-a) b) (i-1-a) (n-(a+2)) U l₀ l
    · simp [hn]

end PairConeInitial
end MolecularGround
