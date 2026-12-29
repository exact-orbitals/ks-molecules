module

public import MolecularGround.Fractional.TrimerMatchingVector
public import MolecularGround.Fractional.TrimerIonContraction

/-! Fix the neutral phase once, preserving the selected ion and the matching estimate. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open MolecularGround.State AtomicTrial ReciprocalCrossing

variable {D K R b : ℝ} {g : EquilateralTrimer D}

lemma PhysicalPair.neutral_phase (P : PhysicalPair g) (hb : |b| = 1) :
    ∃ Q : PhysicalPair g, Q.ion = P.ion ∧ Q.neutralRate = P.neutralRate ∧
      taggedFiber Q.neutral =ᵐ[volume] fun x => b • taggedFiber P.neutral x := by
  let s := P.neutral
  let t := s.comb s b 0
  have he (σ x) : t.ψ σ x = b • s.ψ σ x := by simp [t,comb,of]
  have hn : t.normSq = 1 := by
    have hs : s.normSq = 1 := P.hn.1.1
    rw [← hs,normSq,normSq]
    simp only [he,norm_smul,Real.norm_eq_abs,hb,one_mul]
  have ht : t.energy = s.energy := by
    have h := s.excess_comb s s.energy b 0
    have hz : s.excess s.energy = 0 := P.hn.1.excess_eq_zero
    change t.excess s.energy = _ at h
    simpa [hz,excess,hn,sub_eq_zero,show s.normSq = 1 from P.hn.1.1] using h
  have hm : g.IsNeutralMember t := by
    refine ⟨⟨hn,by rw [ht]; exact P.hn.1.2⟩,?_,?_,?_⟩
    · intro σ
      filter_upwards [P.hn.2.1 σ] with x hx
      simp [he,Complex.real_smul,s,hx]
    · intro σ
      filter_upwards [P.hn.2.2.1 σ] with x hx
      simp [he,s,hx]
    · intro σ hσ
      filter_upwards [P.hn.2.2.2 σ hσ] with x hx
      simp [he,s,hx]
  let Q : PhysicalPair g := ⟨t,P.ion,hm,P.hi,P.real_ion⟩
  refine ⟨Q,rfl,?_,?_⟩
  · change √(2*(P.ion.energy-t.energy)) = _
    rw [ht]
    rfl
  have hs (x) : t.spinor x = b • s.spinor x := by
    ext σ : 1
    exact he σ x
  change taggedFiber t =ᵐ[volume] fun x => b • taggedFiber s x
  filter_upwards [taggedFiber_coe t,taggedFiber_coe s] with x hx hy
  apply Lp.ext
  filter_upwards [hx,hy,Lp.coeFn_smul b (taggedFiber s x)] with y hz hw hu
  rw [hu,Pi.smul_apply,hz,hw,hs,smul_comm]

lemma AtomicTrial.matchingVector_phase (T : AtomicTrial R K) (κ : ℝ)
    (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
    (he : v = fun a => b • evenAssignmentAmplitude a) (x : R3) :
    T.matchingVector g v hv κ x =
      b • T.matchingVector g evenAssignmentAmplitude evenAssignmentAmplitude_norm κ x := by
  apply Lp.ext
  filter_upwards [T.matchingVector_coe g v hv κ x,
    T.matchingVector_coe g evenAssignmentAmplitude evenAssignmentAmplitude_norm κ x,
    Lp.coeFn_smul b (T.matchingVector g evenAssignmentAmplitude evenAssignmentAmplitude_norm κ x)]
    with y hy hz hh
  rw [hh,Pi.smul_apply,hy,hz,matchingProfile,matchingProfile,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold vacancySpin orderedSpin
  rw [he]
  simp only [smul_comm (_ : ℂ) b,← smul_sub]
  rw [smul_comm (1/√2 : ℝ) b,smul_comm _ b]

lemma PhysicalPair.orient_matching (P : PhysicalPair g) (T : AtomicTrial R K)
    (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
    (hphase : ∃ b : ℝ, |b| = 1 ∧ v = fun a => b • evenAssignmentAmplitude a)
    (F : R3 → TaggedSpace 2) (hc : Continuous F) (hf : F =ᵐ[volume] taggedFiber P.neutral) :
    ∃ (Q : PhysicalPair g) (U : R3 → TaggedSpace 2), Q.ion = P.ion ∧
      Q.neutralRate = P.neutralRate ∧ Continuous U ∧ U =ᵐ[volume] taggedFiber Q.neutral ∧
      ∀ x, ‖U x - T.matchingVector g evenAssignmentAmplitude evenAssignmentAmplitude_norm
          Q.neutralRate x‖ = ‖F x - T.matchingVector g v hv P.neutralRate x‖ := by
  obtain ⟨b,hb,he⟩ := hphase
  obtain ⟨Q,hq,hr,ht⟩ := P.neutral_phase hb
  refine ⟨Q,fun x => b • F x,hq,hr,hc.const_smul b,?_,fun x => ?_⟩
  · filter_upwards [ht,hf] with x hx hy
    rw [hx,hy]
  have hs : b*b = 1 := by rw [← sq,← sq_abs,hb,one_pow]
  rw [hr,T.matchingVector_phase _ v hv he]
  conv_rhs =>
    rw [← one_mul ‖_‖,← hb,← Real.norm_eq_abs,← norm_smul,smul_sub,smul_smul,hs,one_smul]

end MolecularGround.Fractional.Trimer
