module
public import MolecularGround.Analysis.PairRegularCoordinateExpansion
public import MolecularGround.Analysis.PairProjectedSource
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The finite vector continuation of the double family. Each
spectator basis vector is continuous, common-weight H², and has zero
trace on its own. Thus log continuation cannot spoil the zero trace
by a cancellation between spectator coordinates. -/
theorem SecondExpansion.exists_regularVectorContinuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ s>0,∀ i : ℕ,∃ K : ℕ,∃ w : Fin K→R3→ℂ,
      (∀ j,Continuous (w j) ∧ IsWeightedH2 s (w j) ∧ w j 0=0) ∧
      ∃ F : Fin K→(Config m×Config 1)×ℝ→ℝ→ℂ,
      (∀ j,IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate/D) (F j) 0) ∧
      (∀ n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
        (E.doubleCoeff i n l₀ l X U ∘ oneConfig)=ᵐ[volume]
          fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) i n X U) • w j y) ∧
      (∀ j,∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R : ℝ,0<R ∧ ∀ (t : ℝ),0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F j (a,t) τ =
          pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly (w j) i n a.1 a.2) t) ∧
      ∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R : ℝ,0<R ∧ ∀ (t : ℝ),0<t → t<R → ∀ τ : ℝ,
        ∀ᵐ y : R3,HasSum (fun n=>(t:ℂ)^n *
            E.doubleCoeff i n (pairCharacteristicInnerLog D slow.rate τ t)
              (pairCharacteristicOuterLog D slow.rate τ t) a.1 a.2 (oneConfig y))
            (Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) •
              (∑ j,F j (a,t) τ • w j y)) := by
  obtain ⟨s,hs,h⟩ := E.exists_regularCoordinateLogExpansion hC hm levels inverse
  refine ⟨s,hs,fun i=>?_⟩
  obtain ⟨K,w,hw,hcoord⟩ := h i
  have hwLp (j : Fin K) : MemLp (w j) 2 volume :=
    ((show HasWeight s (w j) from (hw j).2.1.1)).memLp hs.le
  choose F hF hFe using fun j : Fin K=>
    E.allProjectedContinuation hD hC hm levels inverse i (w j) (hwLp j)
  refine ⟨K,w,hw,F,hF,hcoord,hFe,fun a ha=>?_⟩
  choose R hR he using fun j : Fin K=>hFe j a ha
  choose J hJs hJ hG using fun j : Fin K=>E.allOrderGrowth hD.ne' hC hm levels inverse i (w j) (hwLp j)
  choose S hS hsum using fun j : Fin K=>pairCharacteristicSum_summable_radius D slow.rate
    (fun n=>E.shiftedLogPoly (w j) i n a.1 a.2) (J j) (fun n=>hJ j n a ha.1) (hG j a ha.1 [])
  obtain ⟨T,hT,hTR⟩ := JointLaurentSection.finite_common_radius (fun j=>min (R j) (S j))
    (fun j=>lt_min (hR j) (hS j))
  refine ⟨T,hT,fun t ht htT τ=>?_⟩
  let d := slow.rate
  let l₀ := pairCharacteristicInnerLog D d τ t
  let l := pairCharacteristicOuterLog D d τ t
  have hterm (j : Fin K) : HasSum (fun n=>pairCharacteristicTerm D d τ
        (fun n=>E.shiftedLogPoly (w j) i n a.1 a.2) n t)
        (Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) • F j (a,t) τ) := by
    rw [he j t ht (htT.trans_le ((hTR j).trans (min_le_left _ _))) τ]
    exact (hsum j t ht (htT.trans_le ((hTR j).trans (min_le_right _ _))) τ).hasSum
  have hae := ae_all_iff.2 (fun n : ℕ=>hcoord n l₀ l a.1 a.2 ha.1.2)
  filter_upwards [hae] with y hy
  have hh := LaurentLogSeries.hasSum_finset Finset.univ
    (fun j n=>pairCharacteristicTerm D d τ (fun n=>E.shiftedLogPoly (w j) i n a.1 a.2) n t*w j y)
    (fun j=>(Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) • F j (a,t) τ)*w j y)
    (fun j _=>(hterm j).mul_right (w j y))
  convert hh using 1
  · funext n
    change _*E.doubleCoeff i n l₀ l a.1 a.2 (oneConfig y)=_
    rw [show E.doubleCoeff i n l₀ l a.1 a.2 (oneConfig y)=_ from hy n,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [pairCharacteristicTerm,smul_eq_mul,l₀,l]
    ring
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.real_smul,smul_eq_mul]
    ring

end PairConeInitial
end MolecularGround
