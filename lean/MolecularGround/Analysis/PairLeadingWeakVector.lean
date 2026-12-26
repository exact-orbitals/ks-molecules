module
public import MolecularGround.Analysis.PairLeadingShiftPolynomial
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The order-zero vector coefficient, in arbitrary valid
regular coordinates, satisfies the true level weak equation. -/
theorem SecondExpansion.leading_coordinates_weak (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse)
    {N : ℕ} (w : Fin N→R3→ℂ) (hw : ∀ j,MemLp (w j) 2 volume)
    (hco : ∀ n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff 0 n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) 0 n X U) • w j y)
    {a : Config m×Config 1} (ha : a∈C ×ˢ ({0}ᶜ:Set (Config 1)))
    (τ : ℝ) (η : R3→ℝ) (hη : IsTest η) :
    ∫ y,(mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) •
      (∑ j,pairLogEval 0 τ (E.shiftedLogPoly (w j) 0 0 a.1 a.2) * w j y)=0 := by
  obtain ⟨M,v,hv,hvc⟩ := E.exists_leadingLevelCoordinates hC hm levels inverse
  have hcoef := (hco 0 0 τ a.1 a.2 ha.2).symm.trans (hvc 0 0 τ a.1 a.2 ha.1 ha.2)
  let g : R3→ℝ := fun y=>mol.oneElectron η y-(L+1/2*slow.rate^2)*η y
  have hg : MemLp g 2 volume := by
    simpa only [g,sub_eq_add_neg,neg_mul] using hη.memLp_oneElectron mol (-(L+1/2*slow.rate^2))
  let c := fun j=>pairLogEval 0 τ (E.shiftedLogPoly (v j) 0 0 a.1 a.2)
  have h1 : (∫ y,g y • (∑ j : Fin N,pairLogEval 0 τ (E.shiftedLogPoly (w j) 0 0 a.1 a.2) * w j y)) =
      ∫ y,g y • (∑ j : Fin M,c j • v j y) := by
    apply integral_congr_ae
    filter_upwards [hcoef] with y hy
    rw [←hy]
    rfl
  rw [h1]
  have h2 : (fun y : R3=>g y • (∑ j : Fin M,c j • v j y)) =
      fun y=>∑ j : Fin M,c j * (g y • v j y) := by
    funext y
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _=>by simp only [Complex.real_smul,smul_eq_mul]; ring
  rw [h2,integral_finsetSum]
  · simp only [integral_const_mul]
    exact Finset.sum_eq_zero fun j _=>by rw [(hv j).equation η hη,mul_zero]
  · intro j _
    exact (L2Limit.integrable_smul hg (hv j).memLp).const_mul _

/-- The true shifted order-zero weak equation. The fractional phase
is a common scalar at a fixed direction, and the finite translated
log polynomial is exactly the initial level coefficient at τ+λ. -/
theorem SecondExpansion.leading_shift_weak (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {N : ℕ} (w : Fin N→R3→ℂ) (hw : ∀ j,MemLp (w j) 2 volume)
    (hco : ∀ n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff 0 n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) 0 n X U) • w j y)
    {V : Set (Config m×Config 1)} (hV : V⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (F : Fin N→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ j,IsPairAdmissiblePolynomial V (slow.rate/D) (F j) 0)
    (he : ∀ j,∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F j (a,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly (w j) 0 n a.1 a.2) t)
    {a : Config m×Config 1} (ha : a∈V) {t : ℝ} (ht : t∈Set.Ioo 0 (slow.rate/D))
    (τ lam : ℝ) (η : R3→ℝ) (hη : IsTest η) :
    ∫ y,(mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) •
      (∑ j,(Real.exp (lam*pairPhaseResidue D slow.rate a) • F j (a,t) (τ+lam))*w j y)=0 := by
  have hweak := E.leading_coordinates_weak hC hm levels inverse w hw hco (hV ha).1 (τ+lam) η hη
  let c : ℂ := (Real.exp (lam*pairPhaseResidue D slow.rate a):ℂ) *
    (pairLeadingReducedFactor D slow.rate slow.index (a,t):ℂ)
  let g : R3→ℝ := fun y=>mol.oneElectron η y-(L+1/2*slow.rate^2)*η y
  have hval : (fun y=>g y • (∑ j,(Real.exp (lam*pairPhaseResidue D slow.rate a) •
      F j (a,t) (τ+lam))*w j y)) =
      fun y=>c*(g y • ∑ j,pairLogEval 0 (τ+lam) (E.shiftedLogPoly (w j) 0 0 a.1 a.2)*w j y) := by
    funext y
    simp_rw [E.leading_continuation_formula hD hC hm levels inverse (w _) (hw _) hV (F _) (hF _) (he _) ha ht]
    rw [Finset.smul_sum,Finset.smul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by simp only [Complex.real_smul,c]; ring
  change (∫ y,(fun y=>g y • _ ) y)=0
  rw [hval,integral_const_mul,hweak,mul_zero]

/-- The preserved leading scalar projection forces a nonzero
vector coefficient, not merely a nonzero chart coordinate. -/
theorem SecondExpansion.leading_coordinate_nonzero (E : SecondExpansion B W slow)
    {N : ℕ} (w : Fin N→R3→ℂ)
    (hco : ∀ n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff 0 n l₀ l X U ∘ oneConfig)=ᵐ[volume]
        fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) 0 n X U) • w j y)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) {a : Config m×Config 1}
    (ha : a.2∈({0}ᶜ:Set (Config 1))) (τ : ℝ)
    (hne : pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 a.1 a.2)≠0) :
    ∃ y : R3,∑ j,pairLogEval 0 τ (E.shiftedLogPoly (w j) 0 0 a.1 a.2)*w j y≠0 := by
  by_contra! h
  have hc := hco 0 0 τ a.1 a.2 ha
  have hz : (fun y=>E.doubleCoeff 0 0 0 τ a.1 a.2 (oneConfig y))=ᵐ[volume] 0 := by
    filter_upwards [hc] with y hy
    simpa only [Function.comp_apply,smul_eq_mul,h y,Pi.zero_apply] using hy
  apply hne
  rw [shiftedLogPoly,E.projectedLogPoly_eval φ hφ]
  change (∫ y,inner ℂ (φ y) (E.doubleCoeff 0 0 0 τ a.1 a.2 (oneConfig y)))=0
  calc
    _ = ∫ y : R3,(0:ℂ) := by
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      change E.doubleCoeff 0 0 0 τ a.1 a.2 (oneConfig y)=0 at hy
      rw [hy,inner_zero_right]
    _ = 0 := by simp

end PairConeInitial
end MolecularGround
