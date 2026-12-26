module
public import MolecularGround.Analysis.PairAdjointGrowth
public import MolecularGround.Analysis.PairLowerGrowth
public import MolecularGround.Analysis.PairCoordinateLogExpansion
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- At second order zero the coefficient lies in the single
least ionic level, so arbitrary scalar tests inherit the level bounds. -/
theorem SecondExpansion.leadingGrowth_of_levelGrowth (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (hlev : ∀ φ : R3→ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ →
      PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
        (fun n x=>E.shiftedLogPoly φ 0 n x.1 x.2))
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) (fun n x=>E.shiftedLogPoly φ 0 n x.1 x.2) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  obtain ⟨N,a,ha,horth,hspan⟩ := exists_level_basis levels mol slow.level_neg
  have ha' (j : Fin N) : IsBoundState mol (L+1/2*slow.rate^2) (a j) := by
    rcases ha j with hz|hb
    · have h := horth j j
      simp [hz] at h
    · exact hb
  obtain ⟨M,v,hv,he⟩ := E.exists_leadingLevelSpan hC hm levels inverse
  let levelPoly := fun n (x : Config m×Config 1)=>∑ j : Fin N,
      MvPolynomial.C (∫ y,inner ℂ (φ y) (a j y))*E.shiftedLogPoly (a j) 0 n x.1 x.2
  have hp : PairFamilyGrowth S levelPoly :=
    PairFamilyGrowth.finset_sum hS Finset.univ _ (fun j _=>(PairFamilyGrowth.constPoly hS _).mul hS (hlev _ (ha' j)))
  apply hp.congr hS
  intro n x hx
  apply pairLogEval_injective
  intro l₀ l
  have hX0 := (hC.isOpenCone hm).ne_zero _ hx.1
  have hU0 : x.2≠0 := hx.2
  let X := pairUnit x.1
  let U := pairUnit x.2
  have hX : X∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ hx.1
  have hU : U∈({0}ᶜ:Set (Config 1)) := by
    intro hh
    have h := pairUnit_norm x.2 hU0
    rw [show pairUnit x.2=0 from hh,norm_zero] at h
    norm_num at h
  let amp := E.unitAmplitude l l₀ X U
  have hamp : (amp:ℂ)≠0 := Complex.ofReal_ne_zero.2 (E.unitAmplitude_pos l l₀ X U).ne'
  let u := E.doubleCoeff 0 n l₀ l X U ∘ oneConfig
  have hu : MemLp u 2 volume := E.doubleCoeff_memLp 0 n l₀ l X U
  obtain ⟨c,hc⟩ := he (slow.index+n) l l₀ X U hX hU
  let z : R3→ℂ := ∑ j : Fin M,((amp:ℂ)⁻¹*c j) • v j
  have hz : IsInLevel mol (L+1/2*slow.rate^2) z := by
    apply mem_levelFunctions.1
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (mem_levelFunctions.2 (hv j))
  have huc : u=ᵐ[volume] z := by
    filter_upwards [hc] with y hy
    change E.doubleTerm (slow.index+n) slow.index l l₀ X U (oneConfig y)=_ at hy
    rw [E.doubleTerm_unit _ _ _ _ (pairUnit_norm x.1 hX0) (pairUnit_norm x.2 hU0)] at hy
    have hy' : (amp:ℂ) • u y=∑ j,c j • v j y := by
      simpa only [amp,u,X,U,Function.comp_apply,doubleCoeff,rawCoeff,Nat.add_zero,Complex.real_smul,smul_eq_mul] using hy
    apply (smul_right_injective ℂ hamp)
    change (amp:ℂ) • u y=(amp:ℂ) • z y
    rw [hy']
    simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have hzW := hz.hasWeight levels slow.level_neg (t:=0) (Real.sqrt_pos.2 (by linarith [slow.level_neg]))
  have hl : IsLevelPart mol (L+1/2*slow.rate^2) u z := by
    refine ⟨hz,fun φ hφ=>?_⟩
    calc
      (∫ y,inner ℂ (φ y) (u y-z y))=∫ y : R3,(0:ℂ) := by
        apply integral_congr_ae
        filter_upwards [huc] with y hy
        change inner ℂ (φ y) (u y-z y)=0
        rw [hy,sub_self,inner_zero_right]
      _=0 := by simp
  have hsum := hl.integral_inner_eq_basis a ha' hspan hu (hzW.memLp le_rfl) hφ
  have heq : (∫ y,inner ℂ (φ y) (u y))=(∫ y,inner ℂ (φ y) (z y)) :=
    integral_congr_ae (huc.mono (fun y hy=>congrArg (inner ℂ (φ y)) hy))
  change pairLogEval l₀ l (E.shiftedLogPoly φ 0 n x.1 x.2)=pairLogEval l₀ l (levelPoly n x)
  rw [←E.shiftedLogPoly_unit φ hφ _ _ hC hm hx.1 hx.2,shiftedLogPoly,E.projectedLogPoly_eval _ hφ]
  change (∫ y,inner ℂ (φ y) (u y))=pairLogEval l₀ l (levelPoly n x)
  rw [heq,hsum]
  simp only [levelPoly,pairLogEval,map_sum,map_mul,MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  congr 1
  change _=pairLogEval l₀ l (E.shiftedLogPoly (a j) 0 n x.1 x.2)
  rw [←E.shiftedLogPoly_unit (a j) (ha' j).memLp _ _ hC hm hx.1 hx.2,
    shiftedLogPoly,E.projectedLogPoly_eval _ (ha' j).memLp]
  rfl

/-- All-order geometric bounds, proved by strong induction on the
second Laurent order. Every lower forcing is the true source from the
given formal expansion and the reduced inverse is the physical one. -/
theorem SecondExpansion.allOrderGrowth (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∀ i : ℕ,∀ φ : R3→ℂ,MemLp φ 2 volume →
      PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
        (fun n x=>E.shiftedLogPoly φ i n x.1 x.2) := by
  obtain ⟨t,ht,h⟩ := E.exists_coordinateLogExpansion hC hm levels inverse
  choose K w hw hcoord using h
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih=>
    have hlower (j : ℕ) (hj : j ≤ i) :
        GrowthRepresentation (C ×ˢ ({0}ᶜ:Set (Config 1))) (t/2)
          (fun n l₀ l (x : Config m×Config 1) y=>
            E.shiftedLower j n l₀ l (pairUnit x.1) (pairUnit x.2) (oneConfig y)) :=
      E.shiftedLower_growth_representation hC hm K w hcoord ht hw j
        (fun k hk a=>ih k (lt_of_lt_of_le hk hj) (w k a) ((hw k a).memLp ht.le))
    have hlev : ∀ φ : R3→ℂ,IsBoundState mol (L+1/2*slow.rate^2) φ →
        PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
          (fun n x=>E.shiftedLogPoly φ i n x.1 x.2) :=
      fun φ hφ=>E.levelGrowth_of_lowerRepresentation hD hC hm levels inverse hφ i
        (by positivity) (hlower i le_rfl)
    cases i with
    | zero=>exact E.leadingGrowth_of_levelGrowth hC hm levels inverse hlev
    | succ i=>
      exact E.nextGrowth_of_level_and_lower hD hC hm levels inverse i (by positivity)
        (ih i (by omega)) hlev (hlower i (by omega))

end PairConeInitial
end MolecularGround
