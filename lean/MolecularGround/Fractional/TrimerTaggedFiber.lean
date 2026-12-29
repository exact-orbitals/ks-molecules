module

public import MolecularGround.Fractional.TrimerPhysicalMixture
public import MolecularGround.Analysis.StateLength
public import MolecularGround.Analysis.Exchange

/-! Actual tagged spinor fibers with all spectator coordinates, normalized
so that their squared norms agree with the physical one-point density. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {n : ℕ} {mol : Molecule}

abbrev TaggedSpace (n : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins (n+1))) 2 (volume : Measure (Config n))

variable (s : State mol (n+1))

def taggedSlice (x : R3) (y : Config n) := s.spinor (putAt 0 x y)

open Classical in
def taggedFiber (x : R3) : TaggedSpace n :=
  if h : MemLp (taggedSlice s x) 2 volume then
    √(n+1:ℝ) • h.toLp (taggedSlice s x)
  else 0

lemma taggedSlice_mem : ∀ᵐ x, MemLp (taggedSlice s x) 2 volume :=
  measurePreserving_oneAt.quasiMeasurePreserving.ae
    ((oneLeaves (0:Fin (n+1))).memLp_join s.hasH1Gradient_spinor.memLp)

lemma taggedFiber_coe :
    ∀ᵐ x, ⇑(taggedFiber s x) =ᵐ[volume] fun y => √(n+1:ℝ) • s.spinor (putAt 0 x y) := by
  filter_upwards [taggedSlice_mem s] with x hx
  rw [taggedFiber,dite_eq_left hx]
  exact (Lp.coeFn_smul _ _).trans (hx.coeFn_toLp.mono fun y hy =>
    congrArg (fun z => √(n+1:ℝ) • z) hy)

private def sliceMass (j : Fin (n+1)) (x : R3) :=
  ∫ y, s.totalDensity (putAt j x y)

private lemma putAt_integral {f : Config (n+1) → ℝ} (hf : Integrable f) (j : Fin (n+1)) :
    (Integrable (fun x => ∫ y, f (putAt j x y))) ∧
    (∫ x, ∫ y, f (putAt j x y)) = ∫ y, f y := by
  obtain ⟨-,h₁,h₂⟩ := (oneLeaves j).integral_join hf
  refine ⟨measurePreserving_oneAt.integrable_comp_of_integrable h₁,?_⟩
  rw [← h₂,← measurePreserving_oneAt.map_eq,
    integral_map measurePreserving_oneAt.measurable.aemeasurable
      (by rw [measurePreserving_oneAt.map_eq];exact h₁.aestronglyMeasurable)]
  rfl

private lemma sliceMass_integral (j : Fin (n+1)) {A : Set R3} (ha : MeasurableSet A) :
    ∫ x in A, sliceMass s j x =
      ∫ x, A.indicator (fun _ => (1:ℝ)) (pos x j) * s.totalDensity x := by
  let χ := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable (fun x => χ (pos x j) * s.totalDensity x) :=
    integrable_pos_mul (C := 1) (measurable_const.indicator ha)
      (fun y => by by_cases hy : y ∈ A <;> simp [hy]) s.integrable_totalDensity
  rw [← (putAt_integral hi j).2,← integral_indicator ha]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp_rw [pos_putAt,integral_const_mul]
  by_cases h : x ∈ A <;> simp [h,sliceMass,χ]

private lemma sliceMass_eq (j : Fin (n+1)) :
    sliceMass s j =ᵐ[volume] sliceMass s 0 := by
  have hi (k) : Integrable (sliceMass s k) := (putAt_integral s.integrable_totalDensity k).1
  refine (hi j).ae_eq_of_forall_setIntegral_eq _ _ (hi 0) fun A ha _ => ?_
  rw [sliceMass_integral s j ha,sliceMass_integral s 0 ha]
  let p := Equiv.swap j 0
  rw [← (measurePreserving_permute p).integral_comp (by
    rw [← funext (permuteL_apply p)];exact (permuteL p).toHomeomorph.measurableEmbedding)]
  refine integral_congr_ae ?_
  filter_upwards [s.antisymmetric.sum_norm_sq_permute p] with x hx
  change s.totalDensity (permute p x) = s.totalDensity x at hx
  rw [pos_permute,show p j = 0 by simp [p],hx]

theorem taggedFiber_norm :
    ∀ᵐ x, ‖taggedFiber s x‖ ^ 2 = contactSectorVectorDensity s x := by
  filter_upwards [taggedSlice_mem s,ae_all_iff.mpr (sliceMass_eq s)] with x hx he
  rw [taggedFiber,dite_eq_left hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (by positivity),Lp.norm_toLp,toReal_eLpNorm_sq hx]
  have h : (∫ y, ‖taggedSlice s x y‖ ^ 2) = sliceMass s 0 x :=
    integral_congr_ae (ae_of_all _ fun y => s.length_sq _)
  rw [h]
  change _ = ∑ j, sliceMass s j x
  simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rfl

end MolecularGround.Fractional.Trimer
