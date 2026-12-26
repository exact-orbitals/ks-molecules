module
public import MolecularGround.Analysis.PairH2Basis
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- At a negative level, any L² weak solution has forcing orthogonal to the
entire level, not merely a chosen basis. -/
theorem IsWeakSolution.integral_inner_level_eq_zero (levels : OneElectronLevels)
    (inverse : ReducedInverse) {mol : Molecule} {b : ℝ} (hb : b<0)
    {u f : R3→ℂ} (hu : HasWeight 0 u) (hf : HasWeight 0 f)
    (h : IsWeakSolution mol (b:ℂ) u f) {φ : R3→ℂ} (hφ : IsBoundState mol b φ) :
    ∫ y,inner ℂ (φ y) (f y)=0 := by
  have h0b : 0<Real.sqrt (-2*b) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨P,R,hPR,hP⟩ := exists_isReducedInverse levels inverse mol hb le_rfl h0b
  have hs := (solves_toWeighted_iff le_rfl hu hf).2 h
  have hzero := hPR.eq_zero _ _ hs
  obtain ⟨p,hp,hpEq⟩ := hP f hf
  have hpW := hp.1.hasWeight levels hb h0b
  have hpeq : toWeighted 0 p=toWeighted 0 (fun _=>0) := by
    rw [hpEq,hzero,toWeighted_zero]
  have he := ae_eq_of_toWeighted_eq hpW hasWeight_zero hpeq
  calc
    _ = ∫ y,inner ℂ (φ y) (f y-p y) := integral_congr_ae (he.mono fun y hy=>by simp [hy])
    _ = 0 := hp.2 φ hφ

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The coefficientwise source, projected on an arbitrary bound
state, vanishes at every bidegree. This is the projected transport equation
before the characteristic-variable regrouping. -/
theorem SecondExpansion.bidegreeSource_projected_zero (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {φ : R3→ℂ}
    (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) :
    ∫ y,inner ℂ (φ y) (E.bidegreeSource j J l l₀ X U (oneConfig y))=0 := by
  obtain ⟨t,ht,h⟩ := E.exists_commonWeightedH2Span hC hm levels inverse
  obtain ⟨N,v,hv,hspan,hrep,hsource⟩ := h J
  let f := E.bidegreeSource j J l l₀ X U
  have hf := hsource j l l₀ X U hX hU
  have hfLp : MemLp f 2 volume := by
    have h' := (hf.memLp ht.le).comp_measurePreserving oneConfig.symm.measurePreserving
    have he : (f ∘ oneConfig) ∘ oneConfig.symm = f := by
      funext y
      simp only [Function.comp_apply,oneConfig.apply_symm_apply]
    rwa [he] at h'
  have hu : HasWeight 0 (E.doubleTerm j J l l₀ X U ∘ oneConfig) := by
    unfold HasWeight
    simp only [zero_mul,Real.exp_zero,one_smul]
    exact (E.doubleTerm_memLp j J l l₀ X U).comp_measurePreserving oneConfig.measurePreserving
  exact (E.bidegree_weak hC hm j J l l₀ hX hU hfLp).integral_inner_level_eq_zero levels inverse
    slow.level_neg hu (hf.mono ht.le) hφ

end PairConeInitial
end MolecularGround
