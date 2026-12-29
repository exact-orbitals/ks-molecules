module

public import MolecularGround.Fractional.TrimerIonicOrthogonalSpin
import all MolecularGround.Fractional.TrimerIonicTaggedProjection

/-! Ionic spin embeddings are orthonormal and their exact projections
preserve the physical spectator antisymmetry. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The two normalized tagged-spin embeddings form an orthonormal family. -/
theorem ionicTaggedEmbed_orthonormal {mol : Molecule} (ion : State mol 2)
    (hion : ion.normSq = 1) : Orthonormal ℂ (ionicTaggedEmbed ion) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro τ υ
  let e := oneLeaves (0 : Fin 3)
  have hi :
      ⟪ionicTaggedEmbed ion τ, ionicTaggedEmbed ion υ⟫_ℂ =
        ∫ y, if τ = υ then ∑ σ : Spins 2, (‖ion.ψ σ y‖^2 : ℂ) else 0 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ionicTaggedRaw_memLp ion τ).coeFn_toLp,
      (ionicTaggedRaw_memLp ion υ).coeFn_toLp] with y hτ hυ
    change ionicTaggedEmbed ion τ y = ionicTaggedRaw ion τ y at hτ
    change ionicTaggedEmbed ion υ y = ionicTaggedRaw ion υ y at hυ
    rw [hτ,hυ,PiLp.inner_apply,← e.joinSpin.sum_comp,Fintype.sum_prod_type]
    by_cases h : τ = υ
    · subst υ
      rw [ite_eq_left rfl,Finset.sum_eq_single τ]
      · exact Finset.sum_congr rfl fun σ _ => by
          simp only [e,ionicTaggedRaw_join,ite_true,inner_self_eq_norm_sq_to_K]
          norm_cast
      · intro υ _ hy
        simp [e,ionicTaggedRaw_join,hy]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun σ _ => ?_
      by_cases hs : s = τ
      · have h' : s ≠ υ := fun he => h (hs.symm.trans he)
        simp [e,ionicTaggedRaw_join,h']
      · simp [e,ionicTaggedRaw_join,hs]
  rw [hi]
  by_cases h : τ = υ
  · simp only [ite_eq_left h]
    have hI (σ : Spins 2) : Integrable (fun y => (‖ion.ψ σ y‖^2 : ℂ)) :=
      Complex.ofRealCLM.integrable_comp ((ion.hasH1Gradient σ).integrable_sq) |>.congr
        (.of_forall fun y => by simp)
    rw [integral_finsetSum _ fun σ _ => hI σ]
    have hE (σ : Spins 2) :
        (∫ y, (‖ion.ψ σ y‖^2 : ℂ)) = ((∫ y, ‖ion.ψ σ y‖^2) : ℝ) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
        (Complex.ofRealCLM.integral_comp_comm ((ion.hasH1Gradient σ).integrable_sq))
    simp_rw [hE]
    rw [← Complex.ofReal_sum]
    change (ion.normSq : ℂ) = 1
    rw [hion, Complex.ofReal_one]
  · simp [h]

/-- Exact finite-rank projection onto the physical two-spin ionic span. -/
theorem ionicTaggedProject_eq_sum {mol : Molecule} (ion : State mol 2)
    (hion : ion.normSq = 1) (F : TaggedSpace 2) :
    ionicTaggedProject ion F =
      ∑ τ, ionicTaggedAmplitude ion τ F • ionicTaggedEmbed ion τ := by
  classical
  let v := ∑ τ, ionicTaggedAmplitude ion τ F • ionicTaggedEmbed ion τ
  have hV : v ∈ ionicTaggedSpan ion := Submodule.sum_mem _ fun τ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ,rfl⟩)
  refine Submodule.eq_starProjection_of_mem_orthogonal hV ?_
  apply mem_ionicTaggedOrthogonal
  intro τ
  rw [← ionicTaggedEmbed_inner,inner_sub_right]
  rw [ionicTaggedEmbed_inner,inner_sum, Finset.sum_eq_single τ]
  · rw [inner_smul_right,inner_self_eq_norm_sq_to_K,
      (ionicTaggedEmbed_orthonormal ion hion).norm_eq_one]
    simp
  · intro υ _ hυ
    rw [inner_smul_right,(ionicTaggedEmbed_orthonormal ion hion).2 hυ.symm,mul_zero]
  · simp

/-- The complement is obtained by removing the same physical ion components. -/
theorem ionicTaggedQ_eq_sub {mol : Molecule} (ion : State mol 2)
    (hion : ion.normSq = 1) (F : TaggedSpace 2) :
    ionicTaggedQ ion F =
      F - ∑ τ, ionicTaggedAmplitude ion τ F • ionicTaggedEmbed ion τ := by
  rw [ionicTaggedQ, Submodule.starProjection_orthogonal_val, ← ionicTaggedProject,
    ionicTaggedProject_eq_sum ion hion]


/-- Each physical ground embedding obeys the spectator swap exactly. -/
theorem ionicTaggedEmbed_antisymmetric {mol : Molecule} (ion : State mol 2) (τ : Spins 1) :
    TaggedSpectatorAntisymmetric (ionicTaggedEmbed ion τ) := by
  intro υ σ
  have hφ := (ionicTaggedRaw_memLp ion τ).coeFn_toLp
  filter_upwards [hφ,(measurePreserving_permute spectatorSpinSwap).quasiMeasurePreserving.ae hφ,
    ion.antisymmetric spectatorSpinSwap σ] with y hy hy' hAnti
  change ionicTaggedEmbed ion τ y = ionicTaggedRaw ion τ y at hy
  change ionicTaggedEmbed ion τ (permute spectatorSpinSwap y) =
    ionicTaggedRaw ion τ (permute spectatorSpinSwap y) at hy'
  rw [hy,hy',ionicTaggedRaw_join,ionicTaggedRaw_join]
  by_cases he : υ = τ
  · rw [ite_eq_left he,ite_eq_left he,hAnti,
      Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
    simp
  · simp [he]

/-- The actual normalized tagged neutral vector is spectator-antisymmetric
on almost every fiber, at the given tag slot. -/
theorem physicalTagged_antisymmetric_ae {mol : Molecule} (s : State mol 3) :
    ∀ᵐ x, TaggedSpectatorAntisymmetric (taggedFiber s x) := by
  let e := oneLeaves (0 : Fin 3)
  have hS := measurePreserving_oneAt.quasiMeasurePreserving.ae (s.exists_slice e)
  filter_upwards [taggedFiber_coe s,hS] with x hx hSlice
  intro τ σ
  obtain ⟨t,ht,-⟩ := hSlice τ
  filter_upwards [hx,(measurePreserving_permute spectatorSpinSwap).quasiMeasurePreserving.ae hx,
    t.antisymmetric spectatorSpinSwap σ] with y hy hp ha
  rw [hy,hp]
  simp only [PiLp.smul_apply,State.spinor]
  change √(↑2 + 1 : ℝ) • s.ψ (e.joinSpin (τ,σ ∘ spectatorSpinSwap))
      (e.join (oneAt x) (permute spectatorSpinSwap y)) =
    -(√(↑2 + 1 : ℝ) • s.ψ (e.joinSpin (τ,σ)) (e.join (oneAt x) y))
  rw [← ht, ← ht,ha,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
  simp

private theorem taggedAnti_smul {F : TaggedSpace 2} (hF : TaggedSpectatorAntisymmetric F)
    (c : ℂ) : TaggedSpectatorAntisymmetric (c • F) := by
  intro τ σ
  have hC := Lp.coeFn_smul c F
  filter_upwards [hC,(measurePreserving_permute spectatorSpinSwap).quasiMeasurePreserving.ae hC,
    hF τ σ] with y hy hy' h
  simp only [hy,hy',Pi.smul_apply,PiLp.smul_apply,h,smul_neg]

private theorem taggedAnti_add {F U : TaggedSpace 2} (hF : TaggedSpectatorAntisymmetric F)
    (hU : TaggedSpectatorAntisymmetric U) : TaggedSpectatorAntisymmetric (F+U) := by
  intro τ σ
  have hA := Lp.coeFn_add F U
  filter_upwards [hA,(measurePreserving_permute spectatorSpinSwap).quasiMeasurePreserving.ae hA,
    hF τ σ,hU τ σ] with y hy hy' h h'
  simp only [hy,hy',Pi.add_apply,PiLp.add_apply,h,h',neg_add]

/-- Removing the actual ground span preserves the spectator antisymmetry. -/
theorem ionicTaggedQ_antisymmetric {mol : Molecule} (ion : State mol 2) (hion : ion.normSq = 1)
    {F : TaggedSpace 2} (hF : TaggedSpectatorAntisymmetric F) :
    TaggedSpectatorAntisymmetric (ionicTaggedQ ion F) := by
  classical
  rw [ionicTaggedQ_eq_sub ion hion,sub_eq_add_neg,← neg_one_smul ℂ]
  apply taggedAnti_add hF
  apply taggedAnti_smul
  have hz : TaggedSpectatorAntisymmetric (0 : TaggedSpace 2) := by
    intro τ σ
    have hZ := (Lp.coeFn_zero (E := EuclideanSpace ℂ (Spins 3))
      (p := 2) (μ := (volume : Measure (Config 2))))
    filter_upwards [hZ,(measurePreserving_permute spectatorSpinSwap).quasiMeasurePreserving.ae hZ]
      with y hy hy'
    simp only [hy,hy',Pi.zero_apply,PiLp.zero_apply,neg_zero]
  let B := fun τ => ionicTaggedAmplitude ion τ F • ionicTaggedEmbed ion τ
  suffices hB : ∀ s : Finset (Spins 1), TaggedSpectatorAntisymmetric (∑ τ ∈ s, B τ) from hB Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hz
  | insert τ S hτ ih =>
    rw [Finset.sum_insert hτ]
    exact taggedAnti_add (taggedAnti_smul (ionicTaggedEmbed_antisymmetric ion τ) _) ih

/-- The exact Q projection of a physical neutral has zero ground
overlap in every scalar spin component. -/
theorem physicalTaggedQ_component_orthogonal_ae {D : ℝ} {g : EquilateralTrimer D}
    (P : PhysicalPair g) {F : R3 → TaggedSpace 2} (hF : F =ᵐ[volume] taggedFiber P.neutral) :
    ∀ᵐ x, ∀ σ, ⟪P.ionMode,taggedScalar (ionicTaggedQ P.ion (F x)) σ⟫_ℂ = 0 := by
  filter_upwards [hF,physicalTagged_antisymmetric_ae P.neutral] with x hx hanti
  apply ionicOrthogonal_spinScalar P
  · rw [hx]
    exact ionicTaggedQ_antisymmetric P.ion P.hi.1.1 hanti
  · exact Submodule.starProjection_apply_mem _ _

end MolecularGround.Fractional.ReciprocalCrossing
