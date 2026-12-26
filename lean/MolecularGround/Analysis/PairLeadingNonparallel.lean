module
public import MolecularGround.Analysis.PairLeadingCoordinates
public import MolecularGround.Analysis.PairNonparallelPatch
public import MolecularGround.Analysis.PairLogPolyScaling
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- There is a nonzero leading projection at a nonparallel
angle. The nonparallel restriction is not an added assumption. -/
theorem SecondExpansion.exists_nonzeroLeadingNonparallel (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ φ : R3→ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ ∧
      ∃ τ : ℝ,∃ X U,X∈C ∧ (X,U)∈pairNonparallel m ∧
        pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 X U)≠0 := by
  obtain ⟨N,a,ha,hcoord⟩ := E.exists_leadingLevelCoordinates hC hm levels inverse
  obtain ⟨τ,X,U,hX,hU,hne⟩ := E.doubleCoeff_nonzero
  have hn : ∃ j : Fin N,pairLogEval 0 τ (E.shiftedLogPoly (a j) 0 0 X U)≠0 := by
    by_contra! h
    apply hne
    have he : E.doubleCoeff 0 0 0 τ X U ∘ oneConfig=ᵐ[volume] 0 := by
      refine (hcoord 0 0 τ X U hX hU).trans ?_
      exact ae_of_all _ fun y=>by simp [h]
    -- transfer the AE identity back through the measure-preserving coordinate map
    have he' := oneConfig.symm.measurePreserving.quasiMeasurePreserving.ae he
    filter_upwards [he'] with y hy
    change E.doubleCoeff 0 0 0 τ X U (oneConfig (oneConfig.symm y))=0 at hy
    rwa [oneConfig.apply_symm_apply] at hy
  obtain ⟨j,hj⟩ := hn
  let φ := a j
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  let g (p : Config m×Config 1) := pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 p.1 p.2)
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  have hgs : ContDiffOn ℝ ∞ g S := by
    let K := E.projectedLogDegreeBound slow.index slow.index
    have hK (p : Config m×Config 1) (hp : p∈S) :
        (E.shiftedLogPoly φ 0 0 p.1 p.2).totalDegree≤K := by
      simpa only [shiftedLogPoly,Nat.add_zero,K] using E.projectedLogPoly_degree φ slow.index slow.index p.1 p.2
    have hsm := E.projectedLogPoly_smooth φ slow.index slow.index
    have he : Set.EqOn g (fun p=>∑ r∈Finset.range (K+1),∑ s∈Finset.range (K+1),
          (E.shiftedLogPoly φ 0 0 p.1 p.2).coeff (pairLogMonomial r s)*(0:ℂ)^r*(τ:ℂ)^s) S :=
      fun p hp=>pairLogEval_grid _ (hK p hp) 0 τ
    apply ContDiffOn.congr _ he
    exact ContDiffOn.sum fun r _=>ContDiffOn.sum fun s _=>
      ((hsm (pairLogMonomial r s)).mul contDiffOn_const).mul contDiffOn_const
  let V := S∩g ⁻¹' {0}ᶜ
  have hV : IsOpen V := hgs.continuousOn.isOpen_inter_preimage hS isClosed_singleton.isOpen_compl
  have hVne : V.Nonempty := ⟨(X,U),⟨hX,hU⟩,hj⟩
  have hpos (p : Config m×Config 1) (hp : p∈V) : ∀ ν,pos p.1 ν≠0 :=
    (hC.separated _ hp.1.1).1
  obtain ⟨p,hp,hnp⟩ := pairNonparallel_inter_nonempty (by omega : (0:ℕ) < m) hV hVne hpos
  exact ⟨φ,ha j,τ,p.1,p.2,hp.1.1,hnp,hp.2⟩
end PairConeInitial
end MolecularGround
