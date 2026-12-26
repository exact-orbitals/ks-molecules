module
public import MolecularGround.Analysis.PairProjectedRecurrence
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

theorem SecondExpansion.leadingTransportPoly_zero (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (n : ℕ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈C) (hU' : U∈({0}ᶜ:Set (Config 1)))
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) :
    E.shiftedTransportPoly φ 0 n X U=0 := by
  apply pairLogEval_injective
  intro l₀ l
  rw [E.shiftedTransportPoly_eval φ hφ.memLp]
  have he := E.shiftedTransport_projected hD hC hm levels inverse 0 n l₀ l hX hU hX' hU' hφ
  have hz := oneConfig.measurePreserving.quasiMeasurePreserving.ae (E.shiftedLower_zero n l₀ l X hU')
  change ∀ᵐ y : R3, E.shiftedLower 0 n l₀ l X U (oneConfig y)=0 at hz
  have he' : (∫ y,inner ℂ (φ y) (E.shiftedTransport 0 n l₀ l X U (oneConfig y)))=
      ∫ y,inner ℂ (φ y) (E.shiftedTransport 0 n l₀ l X U (oneConfig y)+E.shiftedLower 0 n l₀ l X U (oneConfig y)) := by
    apply integral_congr_ae
    filter_upwards [hz] with y hy
    rw [hy,add_zero]
  rw [he',he]
  simp [pairLogEval]

/-- The leading projected coefficient is independent of the inner log,
as follows from its resonant equation. -/
lemma SecondExpansion.leadingLogPoly_innerDeriv_zero (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈C) (hU' : U∈({0}ᶜ:Set (Config 1)))
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) :
    pderiv 0 (E.shiftedLogPoly φ 0 0 X U)=0 := by
  have h := E.leadingTransportPoly_zero hD hC hm levels inverse 0 hX hU hX' hU' hφ
  have hd : (slow.rate:ℂ)≠0 := by exact_mod_cast slow.rate_pos.ne'
  unfold shiftedTransportPoly at h
  simp only [Nat.cast_zero,sub_zero,zero_smul,zero_add,Nat.not_lt_zero,if_false,add_zero,Nat.zero_sub,Finset.range_zero,Finset.sum_empty] at h
  exact (smul_eq_zero.1 h).resolve_left hd

end PairConeInitial
end MolecularGround
