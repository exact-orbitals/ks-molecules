module
public import MolecularGround.Analysis.PairPhysicalTransportConjugation
open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The already continued projection at order i gives an
admissible continuation of its true same-index transport coefficients.
This applies to arbitrary L² tests, in particular the reduced-inverse
adjoint test used by the next order. -/
theorem SecondExpansion.transportContinuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : MemLp φ 2 volume) (i : ℕ)
    {F : (Config m×Config 1)×ℝ→ℝ→ℂ}
    (hF : IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate/D) F 0)
    (hFe : ∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
          pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) t) :
    let G := pairReducedTransport D slow.rate slow.index i F
    IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate/D) G 0 ∧
    ∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • G (a,t) τ =
          pairCharacteristicSum D slow.rate τ
            (fun n=>E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2)) t := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  let V := S∩pairNonparallel m
  have hV : IsOpen V := (hC.isOpen.prod isClosed_singleton.isOpen_compl).inter (pairNonparallel_open m)
  have hnp : V⊆pairNonparallel m := Set.inter_subset_right
  refine ⟨hF.reducedTransport hD slow.rate_pos slow.index i hV hnp,fun a ha=>?_⟩
  obtain ⟨R,hR,hfe⟩ := hFe a ha
  obtain ⟨S,hS,hto⟩ := E.exists_transportSum hD hC hm levels inverse hφ i ha.1.1 ha.1.2
  refine ⟨min R (min S (slow.rate/D)),lt_min hR (lt_min hS (div_pos slow.rate_pos hD)),fun t ht ht' τ=>?_⟩
  have htR := ht'.trans_le (min_le_left _ _)
  have htS := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htD := ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h := pairReducedTransport_eq_transport hD slow.rate_pos slow.index i hV hF ha ht htD τ
  dsimp only at h
  have he : (fun s=>Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*s/slow.rate)) • F (a,s) τ)
      =ᶠ[𝓝 t] pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t∈Set.Ioo 0 R from ⟨ht,htR⟩)] with s hs
    exact hfe s hs.1 hs.2 τ
  rw [he.deriv_eq,hfe t ht htR τ] at h
  rw [h]
  have hh := hto τ t ht htS
  dsimp only at hh
  unfold pairTransportZero pairCrossNormalizedJoint pairCrossJoint
  exact hh
end PairConeInitial
end MolecularGround
