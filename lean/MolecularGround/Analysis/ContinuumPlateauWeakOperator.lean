module

public import MolecularGround.Analysis.ContinuumPlateauWeakEquation

/-! Where the source is zero and the contour is a rotated ray, the operator equation gives the
equation in the sense of distributions in Cartesian coordinates. -/

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumPlateauWeakLaplacian
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3→ℂ) (g : Fin 3→R3→ℂ), HasH1Gradient f g → ∃ u : H, J none u =ᵐ[volume] f)
    (θ τ : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (α : ℝ) (Ω : Set R3)
    (hplateau : ∀ x∈Ω, R≤‖x‖ ∧ θ ‖x‖=α ∧ τ ‖x‖=0)
    (v : H)
    (hsource : ∀ u : H, (∀ᵐ x, x∉Ω → J none u x=0) →
      inner ℂ u (continuumTotalContourForm J W E
        (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) v)=0) :
    HasWeakLaplacianIn Ω (J none v) (fun x => mol.continuumPlateauRealCoefficient α E x*J none v x) := by
  intro η hη hηΩ
  obtain ⟨u,hu⟩ := hV (fun x => (η x:ℂ)) (fun i x => ((partialDeriv i η x:ℝ):ℂ))
    (continuumTest_ofReal_hasH1Gradient η hη)
  have hg (i : Fin 3) : J (some i) u =ᵐ[volume] (fun x => ((partialDeriv i η x:ℝ):ℂ)) :=
    (hG u).gradient_ae_eq (continuumTest_ofReal_hasH1Gradient η hη) hu i
  have hu0 : ∀ᵐ x, x∉Ω → J none u x=0 := by
    filter_upwards [hu] with x hx hxo
    rw [hx]
    exact Complex.ofReal_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (fun hm => hxo (hηΩ hm)))
  have h0 := hsource u hu0
  obtain ⟨hDI,hForm⟩ := continuumTotalContourForm_exact_density_and_integrable
    J W mol hW hG θ τ hθ hτm E R T hR hT hQ hτ u v
  have hJet : ∀ᵐ x ∂volume, (fun i => star (J i u x))=continuumTestJet η x := by
    filter_upwards [hu,ae_all_iff.2 hg] with x hx hgx
    funext i
    cases i with
    | none => rw [hx]; simp [continuumTestJet]
    | some i => rw [hgx i]; simp [continuumTestJet]
  have hz (x : R3) : (fun i => J i v x)=continuumFieldJet (J none v) (fun i => J (some i) v) x := by
    funext i
    cases i <;> rfl
  have hAE :
      (fun x => mol.continuumReducedPhysicalDensity R θ τ E x (fun i => star (J i u x)) (fun i => J i v x)) =ᵐ[volume]
      (fun x => mol.continuumReducedPhysicalDensity R θ τ E x (continuumTestJet η x)
        (continuumFieldJet (J none v) (fun i => J (some i) v) x)) := by
    filter_upwards [hJet] with x hx
    change mol.continuumReducedPhysicalDensity R θ τ E x (fun i => star (J i u x)) (fun i => J i v x) = _
    rw [hx,hz]
  have hDtest := hDI.congr hAE
  have hDZ : (∫ x,mol.continuumReducedPhysicalDensity R θ τ E x (continuumTestJet η x)
        (continuumFieldJet (J none v) (fun i => J (some i) v) x))=0 := by
    rw [← integral_congr_ae hAE,← hForm,h0]
  exact continuumPlateauTest_weakEquation mol R α θ τ E Ω hR hplateau η hη hηΩ
    (J none v) (fun i => J (some i) v) (hG v) hDtest hDZ

theorem Molecule.continuumPlateauRealCoefficient_measurable (mol : Molecule) (α : ℝ) (E : ℂ) :
    Measurable (mol.continuumPlateauRealCoefficient α E) := by
  unfold Molecule.continuumPlateauRealCoefficient Molecule.continuumRadialPotential
    continuumRadialInverseDistance continuumRadialDisplacement continuumReciprocalSqrt continuumDirection
  fun_prop

end MolecularGround
