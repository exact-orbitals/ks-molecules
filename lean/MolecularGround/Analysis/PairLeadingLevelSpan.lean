module
public import MolecularGround.Analysis.PairProjectedEquation
public import MolecularGround.Analysis.ReducedSpanTransport
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- All coefficients of total order zero, uniformly over the unbounded first
index and the two logarithms and directions, lie in one level space. -/
theorem SecondExpansion.exists_leadingLevelSpan (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ N : ℕ, ∃ v : Fin N → R3→ℂ,
      (∀ a, IsInLevel mol (L+1/2*slow.rate^2) (v a)) ∧
      ∀ j l l₀ X U, X∈C → U∈({0}ᶜ:Set (Config 1)) →
        ∃ c : Fin N → ℂ,
          E.doubleTerm j slow.index l l₀ X U ∘ oneConfig =ᵐ[volume]
            fun y=>∑ a,c a • v a y := by
  let b := L+1/2*slow.rate^2
  have hb : b<0 := slow.level_neg
  have h0b : 0<Real.sqrt (-2*b) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨P,R,hPR,hP⟩ := exists_isReducedInverse levels inverse mol hb le_rfl h0b
  obtain ⟨N,v,hv,hnorm,hspan⟩ := exists_level_basis levels mol hb
  refine ⟨N,v,hv,fun j l l₀ X U hX hU=>?_⟩
  let u := E.doubleTerm j slow.index l l₀ X U ∘ oneConfig
  let f := E.bidegreeSource j slow.index l l₀ X U
  have hf : f =ᵐ[volume] 0 := E.bidegreeSource_zero j l l₀ X hU
  have hfLp : MemLp f 2 volume := (MemLp.zero : MemLp (0:Config 1→ℂ) 2 volume).ae_eq hf.symm
  have hu : HasWeight 0 u := by
    unfold HasWeight
    simp only [zero_mul,Real.exp_zero,one_smul]
    exact (E.doubleTerm_memLp j slow.index l l₀ X U).comp_measurePreserving oneConfig.measurePreserving
  have hweak0 := E.bidegree_weak hC hm j slow.index l l₀ hX hU hfLp
  have hf0 : f ∘ oneConfig =ᵐ[volume] 0 :=
    oneConfig.measurePreserving.quasiMeasurePreserving.ae hf
  have hweak : IsWeakSolution mol (b:ℂ) u 0 := hweak0.congr Filter.EventuallyEq.rfl hf0
  have hs := (solves_toWeighted_iff le_rfl hu hasWeight_zero).2 hweak
  rw [toWeighted_zero] at hs
  obtain ⟨p,hp,hpEq⟩ := hP u hu
  have he : toWeighted 0 u=toWeighted 0 p := by
    rw [hpEq]
    simpa using hPR.eq_add _ _ hs
  have hp0 : HasWeight 0 p := hp.1.hasWeight levels hb h0b
  have hae := ae_eq_of_toWeighted_eq hu hp0 he
  refine ⟨fun a=>∫ y,inner ℂ (v a y) (p y),?_⟩
  exact hae.trans (ae_of_all _ fun y=>congrFun (hspan p hp.1) y)

end PairConeInitial
end MolecularGround
