module
public import MolecularGround.Analysis.PairAllOrderGrowth
public import MolecularGround.Analysis.OneElectronWeightedConfig
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The leading entire family has continuous level-basis
coordinates. In particular the common coordinate reconstruction does
not discard the vanishing trace. -/
theorem SecondExpansion.exists_leadingLevelCoordinates (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ N : ℕ,∃ a : Fin N→R3→ℂ,
      (∀ j,IsBoundState mol (L+1/2*slow.rate^2) (a j)) ∧
      ∀ n l₀ l X U,X∈C → U∈({0}ᶜ:Set (Config 1)) →
        E.doubleCoeff 0 n l₀ l X U ∘ oneConfig =ᵐ[volume]
          fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (a j) 0 n X U) • a j y := by
  obtain ⟨N,a,ha,horth,hspan⟩ := exists_level_basis levels mol slow.level_neg
  have ha' (j : Fin N) : IsBoundState mol (L+1/2*slow.rate^2) (a j) := by
    rcases ha j with hz|hb
    · have h := horth j j
      simp [hz] at h
    · exact hb
  obtain ⟨M,v,hv,he⟩ := E.exists_leadingLevelSpan hC hm levels inverse
  refine ⟨N,a,ha',fun n l₀ l X U hX hU=>?_⟩
  have hX0 := (hC.isOpenCone hm).ne_zero _ hX
  have hU0 : U≠0 := hU
  let X' := pairUnit X
  let U' := pairUnit U
  have hX' : X'∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ hX
  have hU' : U'∈({0}ᶜ:Set (Config 1)) := by
    intro hh
    have h := pairUnit_norm U hU0
    rw [show pairUnit U=0 from hh,norm_zero] at h
    norm_num at h
  let amp := E.unitAmplitude l l₀ X' U'
  have hamp : (amp:ℂ)≠0 := Complex.ofReal_ne_zero.2 (E.unitAmplitude_pos l l₀ X' U').ne'
  let u := E.doubleCoeff 0 n l₀ l X' U' ∘ oneConfig
  obtain ⟨c,hc⟩ := he (slow.index+n) l l₀ X' U' hX' hU'
  let z : R3→ℂ := ∑ j : Fin M,((amp:ℂ)⁻¹*c j) • v j
  have hz : IsInLevel mol (L+1/2*slow.rate^2) z := by
    apply mem_levelFunctions.1
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (mem_levelFunctions.2 (hv j))
  have huc : u=ᵐ[volume] z := by
    filter_upwards [hc] with y hy
    change E.doubleTerm (slow.index+n) slow.index l l₀ X' U' (oneConfig y)=_ at hy
    rw [E.doubleTerm_unit _ _ _ _ (pairUnit_norm X hX0) (pairUnit_norm U hU0)] at hy
    have hy' : (amp:ℂ) • u y=∑ j,c j • v j y := by
      simpa only [amp,u,X',U',Function.comp_apply,doubleCoeff,rawCoeff,Nat.add_zero,Complex.real_smul,smul_eq_mul] using hy
    apply (smul_right_injective ℂ hamp)
    change (amp:ℂ) • u y=(amp:ℂ) • z y
    rw [hy']
    simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have heq (j : Fin N) : (∫ y,inner ℂ (a j y) (z y))=
      pairLogEval l₀ l (E.shiftedLogPoly (a j) 0 n X U) := by
    rw [←E.shiftedLogPoly_unit (a j) (ha' j).memLp _ _ hC hm hX hU,
      shiftedLogPoly,E.projectedLogPoly_eval _ (ha' j).memLp]
    exact integral_congr_ae (huc.symm.mono fun y hy=>congrArg (inner ℂ (a j y)) hy)
  have hu_eq : E.doubleCoeff 0 n l₀ l X U ∘ oneConfig=u := by
    funext y
    change E.doubleCoeff 0 n l₀ l X U (oneConfig y)=E.doubleCoeff 0 n l₀ l X' U' (oneConfig y)
    unfold X' U' pairUnit
    rw [E.doubleCoeff_outer_homogeneous _ _ _ _ hX _ _ (inv_pos.2 (norm_pos_iff.2 hX0)),
      E.doubleCoeff_inner_homogeneous _ _ _ _ _ hU _ (inv_pos.2 (norm_pos_iff.2 hU0))]
  rw [hu_eq]
  refine huc.trans (ae_of_all _ fun y=>?_ )
  rw [hspan z hz]
  simp_rw [heq]
end PairConeInitial
end MolecularGround
