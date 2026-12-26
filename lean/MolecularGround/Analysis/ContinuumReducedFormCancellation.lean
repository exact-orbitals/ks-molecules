module
public import MolecularGround.Analysis.ContinuumIntegratedForm
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem continuumComplexPair_integrable {a b : R3→ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => inner ℂ (a x) (b x)) := by
  apply (L2.integrable_inner (𝕜:=ℂ) (ha.toLp a) (hb.toLp b)).congr
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy]


theorem continuumTotalContourForm_reduced_density_integral
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • J none v x)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (E : ℂ) (A : ContinuumBoundedCoefficients) (u v : H) (D : R3→ℂ)
    (hPoint : ∀ x, x≠0 →
      let w := fun i=>star (J i u x)
      let z := fun i=>J i v x
      continuumFormDensity J mol E A u v x =
        D x+(1/2:ℂ)*(continuumPhysicalRadialJetPair (continuumDirection x) w z-
          continuumRadialJetPair ‖x‖ (continuumDirection x) w z)) :
    Integrable D volume ∧ inner ℂ u (continuumTotalContourForm J W E A v)=∫ x,D x := by
  let w : R3 → ContinuumJetIndex → ℂ := fun x i => star (J i u x)
  let z : R3 → ContinuumJetIndex → ℂ := fun x i => J i v x
  let P : R3→ℂ := fun x => continuumPhysicalRadialJetPair (continuumDirection x) (w x) (z x)
  let Q : R3→ℂ := fun x => continuumRadialJetPair ‖x‖ (continuumDirection x) (w x) (z x)
  let F := continuumFormDensity J mol E A u v

  have hP (x : R3) : P x=inner ℂ (continuumWeakRadialJet (fun i => J (some i) u) x)
      (continuumWeakRadialJet (fun i => J (some i) v) x) := by
    have hh := continuumPhysicalRadialJetPair_inner (J none u) (J none v)
      (fun i => J (some i) u) (fun i => J (some i) v) x
    have hw : (fun i => star (match i with | none=>J none u x | some j=>J (some j) u x))=w x := by
      funext i
      cases i <;> rfl
    have hz : (fun i => match i with | none=>J none v x | some j=>J (some j) v x)=z x := by
      funext i
      cases i <;> rfl
    exact (congrArg₂ (continuumPhysicalRadialJetPair (continuumDirection x)) hw hz).symm.trans hh
  have hQ' (x : R3) : Q x=inner ℂ (continuumWeakReducedRadialJet (J none u) (fun i => J (some i) u) x)
      (continuumWeakReducedRadialJet (J none v) (fun i => J (some i) v) x) := by
    have hh := continuumRadialJetPair_inner (J none u) (J none v)
      (fun i => J (some i) u) (fun i => J (some i) v) x
    have hw : (fun i => star (match i with | none=>J none u x | some j=>J (some j) u x))=w x := by
      funext i
      cases i <;> rfl
    have hz : (fun i => match i with | none=>J none v x | some j=>J (some j) v x)=z x := by
      funext i
      cases i <;> rfl
    exact (congrArg₂ (continuumRadialJetPair ‖x‖ (continuumDirection x)) hw hz).symm.trans hh
  have hPI : Integrable P := by
    apply (continuumComplexPair_integrable (continuumWeakRadialJet_memLp (hG u))
      (continuumWeakRadialJet_memLp (hG v))).congr
    exact Eventually.of_forall (fun x => (hP x).symm)
  have hQI : Integrable Q := by
    apply (continuumComplexPair_integrable (continuumWeakReducedRadialJet_memLp (hG u))
      (continuumWeakReducedRadialJet_memLp (hG v))).congr
    exact Eventually.of_forall (fun x => (hQ' x).symm)
  have hPQ : (∫ x,P x)=∫ x,Q x := by
    simp_rw [hP,hQ']
    exact (continuumWeakReducedRadialJet_pairing (hG u) (hG v)).symm
  have hFI : Integrable F := continuumFormDensity_integrable J W mol hW E A u v
  have hDiff : Integrable (fun x => (1/2:ℂ)*(P x-Q x)) := (hPI.sub hQI).const_mul _

  have hAE : F =ᵐ[volume] (fun x=>D x+(1/2:ℂ)*(P x-Q x)) := by
    have h0 : ∀ᵐ x : R3, x≠0 := by
      filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
      simpa using hx
    filter_upwards [h0] with x hx
    exact hPoint x hx
  have hDI : Integrable D := by
    apply (hFI.sub hDiff).congr
    filter_upwards [hAE] with x hx
    change F x-(1/2:ℂ)*(P x-Q x)=D x
    rw [hx,add_sub_cancel_right]
  refine ⟨hDI,?_⟩
  rw [continuumTotalContourForm_integralDensity J W mol hW]
  change (∫ x,F x)=∫ x,D x
  rw [integral_congr_ae hAE,integral_add hDI hDiff,integral_const_mul,integral_sub hPI hQI,hPQ,
    sub_self,mul_zero,add_zero]


end MolecularGround
