module

public import MolecularGround.Fractional.TrimerIonicTaggedProjection
public import MolecularGround.Fractional.TrimerIonGroundProjection

/-! The tagged singlet orthogonality removes the scalar ground mode
in every spin component of a spectator-antisymmetric vector. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

abbrev spectatorSpinSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Antisymmetry in the two spectator positions and spins. -/
def TaggedSpectatorAntisymmetric (F : TaggedSpace 2) : Prop :=
  ∀ (τ : Spins 1) (σ : Spins 2), ∀ᵐ y,
    F (permute spectatorSpinSwap y) ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ ∘ spectatorSpinSwap)) =
      -F y ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ))

/-- The scalar spatial L² wave in one of the physical tagged spin components. -/
def taggedScalar (F : TaggedSpace 2) (σ : Spins 3) : IonSpace :=
  (EuclideanSpace.proj (𝕜 := ℂ) σ).compLpL 2 volume F

theorem taggedScalar_ae (F : TaggedSpace 2) (σ : Spins 3) :
    ∀ᵐ y, taggedScalar F σ y = F y σ :=
  (EuclideanSpace.proj (𝕜 := ℂ) σ).coeFn_compLpL F

private theorem taggedOverlap_integral {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
    (F : TaggedSpace 2) (σ : Spins 3) :
    ⟪P.ionMode,taggedScalar F σ⟫_ℂ = ∫ y, ⟪P.ionMode y,F y σ⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((taggedScalar_ae F σ).mono fun y hy => congrArg
    (fun z => ⟪P.ionMode y,z⟫_ℂ) hy)

private theorem taggedOverlap_swap {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
    {F : TaggedSpace 2} (hanti : TaggedSpectatorAntisymmetric F) (τ : Spins 1) (σ : Spins 2) :
    let e := oneLeaves (0 : Fin 3)
    ⟪P.ionMode,taggedScalar F (e.joinSpin (τ,σ ∘ spectatorSpinSwap))⟫_ℂ =
      -⟪P.ionMode,taggedScalar F (e.joinSpin (τ,σ))⟫_ℂ := by
  intro e
  rw [taggedOverlap_integral,taggedOverlap_integral,← integral_neg]
  rw [← (measurePreserving_permute spectatorSpinSwap).integral_comp (by
    rw [← funext (permuteL_apply spectatorSpinSwap)]
    exact (permuteL spectatorSpinSwap).toHomeomorph.measurableEmbedding)]
  apply integral_congr_ae
  filter_upwards [P.ionMode_symmetric spectatorSpinSwap,hanti τ σ] with y hφ hF
  change ⟪P.ionMode (permute spectatorSpinSwap y),
    F (permute spectatorSpinSwap y) (e.joinSpin (τ,σ ∘ spectatorSpinSwap))⟫_ℂ = _
  rw [hφ,hF,inner_neg_right]

private theorem ionicTaggedAmplitude_eq_overlaps {D : ℝ} {g : EquilateralTrimer D}
    (P : PhysicalPair g) (F : TaggedSpace 2) (τ : Spins 1) :
    ionicTaggedAmplitude P.ion τ F =
      ∑ σ : Spins 2, PhysicalPair.singletAmplitude σ •
        ⟪P.ionMode,taggedScalar F ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ))⟫_ℂ := by
  unfold ionicTaggedAmplitude
  simp only [sum_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [L2.inner_def,taggedOverlap_integral,← integral_smul]
  apply integral_congr_ae
  filter_upwards [(P.ion.hasH1Gradient σ).memLp.coeFn_toLp, P.ionMode_reconstruct σ,
    taggedScalar_ae F ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ))] with y hy hs hF
  change ⟪((P.ion.hasH1Gradient σ).memLp.toLp (P.ion.ψ σ)) y,
    taggedScalar F ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ)) y⟫_ℂ = _
  rw [hy,hs,hF,RCLike.real_smul_eq_coe_smul (K := ℂ) (PhysicalPair.singletAmplitude σ),
    inner_smul_real_left]

/-- Singlet orthogonality plus physical spectator antisymmetry implies
orthogonality to the scalar ionic ground in all eight spin components. -/
theorem ionicOrthogonal_spinScalar {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
    {F : TaggedSpace 2} (hanti : TaggedSpectatorAntisymmetric F)
    (hOrth : F ∈ (ionicTaggedSpan P.ion)ᗮ) :
    ∀ ν : Spins 3, ⟪P.ionMode,taggedScalar F ν⟫_ℂ = 0 := by
  let e := oneLeaves (0 : Fin 3)
  suffices h : ∀ τ σ, ⟪P.ionMode,taggedScalar F (e.joinSpin (τ,σ))⟫_ℂ = 0 by
    intro ν
    obtain ⟨⟨τ,σ⟩,rfl⟩ := e.joinSpin.surjective ν
    exact h τ σ
  intro τ σ
  let c := fun σ => ⟪P.ionMode,taggedScalar F (e.joinSpin (τ,σ))⟫_ℂ
  have hc (σ : Spins 2) : c (σ ∘ spectatorSpinSwap) = -c σ := taggedOverlap_swap P hanti τ σ
  have hz : ionicTaggedAmplitude P.ion τ F = 0 := by
    rw [← ionicTaggedEmbed_inner]
    exact (Submodule.mem_orthogonal _ _).mp hOrth _ (Submodule.subset_span ⟨τ,rfl⟩)
  have hCspin : ∀ σ : Spins 2, σ 0 = σ 1 → c σ = 0 := by
    intro σ hσ
    have hInv : σ ∘ spectatorSpinSwap = σ := by
      exact (show ∀ σ : Spins 2, σ 0 = σ 1 → σ ∘ spectatorSpinSwap = σ by decide +kernel) σ hσ
    have h := hc σ
    rw [hInv] at h
    linear_combination h / 2
  have hSwap : (![0,1] : Spins 2) ∘ spectatorSpinSwap = ![1,0] := by decide
  have hpm : c ![1,0] = -c ![0,1] := by simpa only [hSwap] using hc ![0,1]
  rw [ionicTaggedAmplitude_eq_overlaps P F τ] at hz
  change (∑ σ : Spins 2, PhysicalPair.singletAmplitude σ • c σ) = 0 at hz
  have hSpin : (Finset.univ : Finset (Spins 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
  rw [hSpin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hCspin ![0,0] rfl,hCspin ![1,1] rfl,hpm] at hz
  have hp : c ![0,1] = 0 := by
    simp only [PhysicalPair.singletAmplitude, ite_true,
      ite_eq_right (by decide : (![1,0] : Spins 2) ≠ ![0,1]),smul_zero,zero_add,add_zero] at hz
    rw [neg_smul,smul_neg,neg_neg, ← two_smul ℝ,smul_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt (by positivity))
  have hh : σ = ![0,1] ∨ σ = ![1,0] ∨ σ 0 = σ 1 := by revert σ; decide
  change c σ = 0
  rcases hh with rfl|rfl|hEq
  · exact hp
  · rw [hpm,hp,neg_zero]
  · exact hCspin σ hEq

end MolecularGround.Fractional.ReciprocalCrossing
