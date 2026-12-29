module

public import MolecularGround.Fractional.TrimerIonicTaggedChannel

/-! The exact tagged ionic ground span and its orthogonal complement
in the same spectator-spin Hilbert space. -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- Inserting the ion wave in one tagged spin component. -/
def ionicTaggedRaw {mol : Molecule} (ion : State mol 2) (τ : Spins 1) (z : Config 2) :
    EuclideanSpace ℂ (Spins 3) :=
  let e := oneLeaves (0 : Fin 3)
  WithLp.toLp 2 fun i => if (e.joinSpin.symm i).1 = τ then ion.ψ (e.joinSpin.symm i).2 z else 0

theorem ionicTaggedRaw_memLp {mol : Molecule} (ion : State mol 2) (τ : Spins 1) :
    MemLp (ionicTaggedRaw ion τ) 2 volume := by
  let e := oneLeaves (0 : Fin 3)
  apply MemLp.of_eval_piLp
  intro i
  by_cases h : (e.joinSpin.symm i).1 = τ
  · simpa only [ionicTaggedRaw,e,h,ite_true] using (ion.hasH1Gradient (e.joinSpin.symm i).2).memLp
  · simpa only [ionicTaggedRaw,e,h,ite_false] using (MemLp.zero' : MemLp (fun _ : Config 2 => (0 : ℂ)) 2 volume)

/-- The tagged ion embedding in its physical Hilbert space. -/
def ionicTaggedEmbed {mol : Molecule} (ion : State mol 2) (τ : Spins 1) : TaggedSpace 2 :=
  (ionicTaggedRaw_memLp ion τ).toLp (ionicTaggedRaw ion τ)

private lemma ionicTaggedRaw_join {mol : Molecule} (ion : State mol 2)
    (τ υ : Spins 1) (σ : Spins 2) (z : Config 2) :
    ionicTaggedRaw ion τ z ((oneLeaves (0 : Fin 3)).joinSpin (υ,σ)) =
      if υ = τ then ion.ψ σ z else 0 := by
  simp [ionicTaggedRaw]

/-- The coefficient computed by the spin contraction is the Hilbert
inner product against exactly this embedded ion. -/
theorem ionicTaggedEmbed_inner {mol : Molecule} (ion : State mol 2) (τ : Spins 1)
    (F : TaggedSpace 2) : ⟪ionicTaggedEmbed ion τ,F⟫_ℂ = ionicTaggedAmplitude ion τ F := by
  let e := oneLeaves (0 : Fin 3)
  let L (σ : Spins 2) := EuclideanSpace.proj (𝕜 := ℂ) (e.joinSpin (τ,σ))
  let u (σ : Spins 2) := (ion.hasH1Gradient σ).memLp.toLp (ion.ψ σ)
  have hi (σ : Spins 2) :
      Integrable (fun z => ⟪u σ z,L σ (F z)⟫_ℂ) := by
    exact (L2.integrable_inner (u σ) ((L σ).compLpL 2 volume F)).congr
      (((L σ).coeFn_compLpL F).mono fun z hz => by simp only [hz])
  unfold ionicTaggedAmplitude
  simp only [sum_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,L2.inner_def]
  change (∫ z, ⟪ionicTaggedEmbed ion τ z,F z⟫_ℂ) =
    ∑ σ, ∫ z, ⟪u σ z,((L σ).compLpL 2 volume F) z⟫_ℂ
  trans (∫ z, ∑ σ, ⟪u σ z,L σ (F z)⟫_ℂ)
  · refine integral_congr_ae ?_
    filter_upwards [(ionicTaggedRaw_memLp ion τ).coeFn_toLp,
      ae_all_iff.2 (fun σ => (ion.hasH1Gradient σ).memLp.coeFn_toLp)] with z hz hu
    change (ionicTaggedEmbed ion τ : Config 2 → EuclideanSpace ℂ (Spins 3)) z =
      ionicTaggedRaw ion τ z at hz
    rw [hz,PiLp.inner_apply,← e.joinSpin.sum_comp,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single τ]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      change _ = ⟪u σ z,(F z) (e.joinSpin (τ,σ))⟫_ℂ
      rw [show u σ z = ion.ψ σ z from hu σ]
      simp [e,ionicTaggedRaw_join]
    · intro υ _ hυ
      simp [e,ionicTaggedRaw_join,hυ]
    · simp
  · rw [integral_finsetSum _ fun σ _ => hi σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact integral_congr_ae (((L σ).coeFn_compLpL F).mono fun z hz => congrArg (fun q => ⟪u σ z,q⟫_ℂ) hz.symm)

/-- The exact two-dimensional ionic ground span, once scalar ion
simplicity has been supplied by the fixed-sector spectral argument. -/
def ionicTaggedSpan {mol : Molecule} (ion : State mol 2) :
    Submodule ℂ (TaggedSpace 2) := Submodule.span ℂ (range (ionicTaggedEmbed ion))

/-- Vanishing of both spin coefficients is exact orthogonality to the
ground span, with no approximation of the ion or the tagged fiber. -/
theorem mem_ionicTaggedOrthogonal {mol : Molecule} (ion : State mol 2) (F : TaggedSpace 2)
    (h : ∀ τ, ionicTaggedAmplitude ion τ F = 0) : F ∈ (ionicTaggedSpan ion)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
  refine Submodule.span_induction (p := fun u _ => ⟪u,F⟫_ℂ = 0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨τ,rfl⟩
    exact (ionicTaggedEmbed_inner ion τ F).trans (h τ)
  · exact inner_zero_left _
  · intro a b _ _ ha hb
    simp only [inner_add_left,ha,hb,add_zero]
  · intro a b _ hb
    simp only [inner_smul_left,hb,mul_zero]

/-- At a zero of the signed physical scalar, its continuous full
tagged fiber is already in the ionic orthogonal complement. -/
theorem physicalTagged_mem_ionicOrthogonal_at_zero {D : ℝ} {g : EquilateralTrimer D}
    (P : PhysicalPair g) {F : R3 → TaggedSpace 2} (hF : Continuous F)
    (hFe : F =ᵐ[volume] taggedFiber P.neutral) {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re) {x : R3} (hx : b x = 0) :
    F x ∈ (ionicTaggedSpan P.ion)ᗮ := by
  obtain ⟨hUp,hDown⟩ := ionicTaggedAmplitude_eq P hF hFe hb hbe
  apply mem_ionicTaggedOrthogonal
  intro τ
  have hSpin : τ = (fun _ => 0) ∨ τ = (fun _ => 1) := by
    revert τ
    decide +kernel
  rcases hSpin with rfl|rfl
  · rw [hUp,hx,Complex.ofReal_zero]
  · exact hDown x


instance ionicTaggedSpan_finite {mol : Molecule} (ion : State mol 2) :
    FiniteDimensional ℂ (ionicTaggedSpan ion) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Orthogonal projection onto the exact embedded two-spin ion span. -/
def ionicTaggedProject {mol : Molecule} (ion : State mol 2) :
    TaggedSpace 2 →L[ℂ] TaggedSpace 2 := (ionicTaggedSpan ion).starProjection

/-- Orthogonal projection onto its complement. -/
def ionicTaggedQ {mol : Molecule} (ion : State mol 2) :
    TaggedSpace 2 →L[ℂ] TaggedSpace 2 := (ionicTaggedSpan ion)ᗮ.starProjection

theorem physicalTagged_Q_at_zero {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
    {F : R3 → TaggedSpace 2} (hF : Continuous F) (hFe : F =ᵐ[volume] taggedFiber P.neutral)
    {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re) {x : R3} (hx : b x = 0) :
    ionicTaggedQ P.ion (F x) = F x := by
  unfold ionicTaggedQ
  exact Submodule.starProjection_eq_self_iff.2
    (physicalTagged_mem_ionicOrthogonal_at_zero P hF hFe hb hbe hx)

end MolecularGround.Fractional.ReciprocalCrossing
