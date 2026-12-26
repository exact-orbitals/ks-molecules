module
public import MolecularGround.Analysis.PairInverse
open MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Normalize the weak bidegree equation at unit directions
before summation, including the full transport and strict-lower source. -/
theorem SecondExpansion.shifted_weak_identity (E : SecondExpansion B W slow)
    (hD : D ≠ 0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (i n : ℕ) (l₀ l : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖ = 1) (hU : ‖U‖ = 1) (hX' : X ∈ C) (hU' : U ∈ ({0}ᶜ:Set (Config 1)))
    (η : R3→ℝ) (hη : IsTest η) :
    (∫ y,(mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) • E.doubleCoeff (i+1) n l₀ l X U (oneConfig y)) =
      -(∫ y,η y • (E.shiftedTransport i n l₀ l X U (oneConfig y)+E.shiftedLower i n l₀ l X U (oneConfig y))) := by
  obtain ⟨t,ht,h⟩ := E.exists_commonWeightedH2Span hC hm levels inverse
  let j := slow.index+n
  let J := slow.index+i+1
  obtain ⟨N,v,hv,hspan,hrep,hsource⟩ := h J
  let f := E.bidegreeSource j J l l₀ X U
  have hf := hsource j l l₀ X U hX' hU'
  have hfLp : MemLp f 2 volume := by
    have h' := (hf.memLp ht.le).comp_measurePreserving oneConfig.symm.measurePreserving
    have he : (f ∘ oneConfig) ∘ oneConfig.symm = f := by
      funext y
      simp only [Function.comp_apply,oneConfig.apply_symm_apply]
    rwa [he] at h'
  have hw := E.bidegree_weak hC hm j J l l₀ hX' hU' hfLp η hη
  have hw' := (isWeakSolution_iff ((E.doubleTerm_memLp j J l l₀ X U).comp_measurePreserving
    oneConfig.measurePreserving) (hf.memLp ht.le)).1 (E.bidegree_weak hC hm j J l l₀ hX' hU' hfLp) η hη
  let a := E.unitAmplitude l l₀ X U
  have ha : a≠0 := (E.unitAmplitude_pos l l₀ X U).ne'
  have he := oneConfig.measurePreserving.quasiMeasurePreserving.ae
    (E.shiftedTransport_eq_source hD hC hm i n l₀ l hX hU hX' hU')
  have hleft : (∫ y,(mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) •
      (E.doubleTerm j J l l₀ X U ∘ oneConfig) y) =
      a • ∫ y,(mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) • E.doubleCoeff (i+1) n l₀ l X U (oneConfig y) := by
    rw [←integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [Function.comp_apply,E.doubleTerm_unit j J l l₀ hX hU]
    change _ • a • E.doubleCoeff (i+1) n l₀ l X U (oneConfig y) = _
    exact smul_comm _ _ _
  have hright : (∫ y,η y • (f ∘ oneConfig) y) =
      a • -(∫ y,η y • (E.shiftedTransport i n l₀ l X U (oneConfig y)+E.shiftedLower i n l₀ l X U (oneConfig y))) := by
    rw [←integral_neg,←integral_smul]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    have hy' := congrArg Neg.neg hy
    simp only [Pi.neg_apply,neg_neg,neg_smul] at hy'
    change η y • E.bidegreeSource j J l l₀ X U (oneConfig y)=_
    rw [hy']
    simp only [smul_neg,smul_smul]
    rw [mul_comm]
  rw [hleft,hright] at hw'
  exact (smul_right_injective ℂ ha) hw'

end MolecularGround.PairConeInitial
