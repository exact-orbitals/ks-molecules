module

public import MolecularGround.Analysis.ContinuumPhysicalForm
public import MolecularGround.Analysis.ContinuumFredholmCoercive
public import MolecularGround.Analysis.ContinuumFormResolvent

/-! For a nonreal energy the operator of the contour without rotation is invertible from the form
domain to its dual, by the shifted inverse. -/

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumRealCoulombForm_self
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (E : ℂ) (u : H) :
    inner ℂ u (continuumRealCoulombForm J W E u) =
      (1/2:ℂ)*(∑ i : Fin 3, (‖J (some i) u‖^2:ℝ)) -
      inner ℂ (J none u) (W u) - E*(‖J none u‖^2:ℝ) := by
  unfold continuumRealCoulombForm
  simp only [sub_apply,smul_apply,sum_apply,ContinuousLinearMap.comp_apply,
    inner_smul_right,inner_sub_right,inner_sum,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem continuumRealCoulombForm_shifted_isUnit
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (hN : ∀ u, ‖u‖^2=‖J none u‖^2+∑ i : Fin 3, ‖J (some i) u‖^2)
    (c : ℝ) (hc : 1+2*‖W‖^2≤c) :
    IsUnit (continuumRealCoulombForm J W (-(c:ℂ))) := by
  apply continuum_coercive_isUnit _ (1/4) (by norm_num)
  intro u
  rw [continuumRealCoulombForm_self]
  have h1 := Complex.re_le_norm (inner ℂ (J none u) (W u))
  have h2 := norm_inner_le_norm (𝕜:=ℂ) (J none u) (W u)
  have h3 := mul_le_mul_of_nonneg_left (W.le_opNorm u) (norm_nonneg (J none u))
  have h4 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖J none u‖)
  have h5 := sq_nonneg (‖u‖/2-‖W‖*‖J none u‖)
  simp [Complex.sub_re,Complex.mul_re,Complex.neg_re]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]

  nlinarith only [hN u,h1,h2,h3,h4,h5]

theorem continuumRealCoulombForm_shift
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (c : ℝ) (E : ℂ) :
    continuumRealCoulombForm J W E =
      continuumRealCoulombForm J W (-(c:ℂ))-((c:ℂ)+E) • ((J none).adjoint ∘L J none) := by
  unfold continuumRealCoulombForm
  simp only [add_smul,neg_smul]
  abel

theorem continuumRealCoulombForm_shifted_eq_B
    (mol : Molecule) (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (W : H →L[ℂ] ContinuumL2)
    (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ), HasH1Gradient f g → ∃ y : H, J none y =ᵐ[volume] f)
    (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
    (hB : IsShiftedInverse mol c B)
    (hT : IsUnit (continuumRealCoulombForm J W (-(c:ℂ)))) :
    B=J none ∘L Ring.inverse (continuumRealCoulombForm J W (-(c:ℂ))) ∘L (J none).adjoint := by
  ext1 f
  obtain ⟨g,hf⟩ := hB.exists_isFormSolution f
  obtain ⟨y,hy⟩ := hV (B f) g hf.hasH1Gradient
  have hgrad (i : Fin 3) : J (some i) y =ᵐ[volume] g i :=
    (hG y).gradient_ae_eq hf.hasH1Gradient hy i
  have hBy : B f=J none y := Lp.ext hy.symm
  have hform (v : H) :
      inner ℂ v (continuumRealCoulombForm J W (-(c:ℂ)) y) = inner ℂ v ((J none).adjoint f) := by
    rw [continuumRealCoulombForm_pairing J W mol hW,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
    have h1 (i : Fin 3) : (∫ x,inner ℂ (J (some i) v x) (J (some i) y x)) =
        ∫ x,inner ℂ (J (some i) v x) (g i x) := by
      apply integral_congr_ae
      filter_upwards [hgrad i] with x hx
      rw [hx]
    have h2 : (∫ x,inner ℂ (J none v x) (mol.potential x • J none y x)) =
        ∫ x,inner ℂ (J none v x) (mol.potential x • B f x) := by
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      rw [hx]
    have h3 : (∫ x,inner ℂ (J none v x) (J none y x)) =
        ∫ x,inner ℂ (J none v x) (B f x) := by
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      rw [hx]
    simp_rw [h1,h2,h3]
    have hh := hf.form (J none v) (fun i => J (some i) v) (hG v)
    simp only [RCLike.ofReal_div,RCLike.ofReal_one,RCLike.ofReal_ofNat] at hh

    rw [neg_mul,sub_neg_eq_add,sub_add_eq_add_sub]
    exact hh
  have hTy : continuumRealCoulombForm J W (-(c:ℂ)) y=(J none).adjoint f := by
    exact ext_inner_left ℂ hform
  have hInv := congrArg (fun L : H →L[ℂ] H => L y) (Ring.inverse_mul_cancel _ hT)
  change Ring.inverse (continuumRealCoulombForm J W (-(c:ℂ)))
    (continuumRealCoulombForm J W (-(c:ℂ)) y)=y at hInv
  rw [hTy] at hInv
  change B f=J none (Ring.inverse (continuumRealCoulombForm J W (-(c:ℂ))) ((J none).adjoint f))
  rw [hInv,hBy]

theorem continuumRealCoulombForm_nonreal_isUnit
    (mol : Molecule) (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (W : H →L[ℂ] ContinuumL2)
    (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ), HasH1Gradient f g → ∃ y : H, J none y =ᵐ[volume] f)
    (hN : ∀ u, ‖u‖^2=‖J none u‖^2+∑ i : Fin 3, ‖J (some i) u‖^2)
    (E : ℂ) (hE : E.im≠0) :
    IsUnit (continuumRealCoulombForm J W E) := by
  obtain ⟨c₀,hc₀,hB⟩ := exists_isShiftedInverse mol
  let c := max c₀ (1+2*‖W‖^2)
  obtain ⟨B,hB⟩ := hB c (le_max_left _ _)
  have hT := continuumRealCoulombForm_shifted_isUnit J W hN c (le_max_right _ _)
  have hEq := continuumRealCoulombForm_shifted_eq_B mol J W hW hG hV c B hB hT
  rw [continuumRealCoulombForm_shift J W c E]
  exact continuumFormResolvent_isUnit _ hT (J none) B hB.isPositive.isSelfAdjoint hEq _
    (by simpa using hE)

end MolecularGround
