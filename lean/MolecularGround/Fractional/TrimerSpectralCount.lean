module

public import MolecularGround.Fractional.TrimerSixTrials
public import MolecularGround.Fractional.TrimerHeatCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Counting low spatial modes by the positive part of the resolvent polynomial. -/

open MeasureTheory
open scoped InnerProductSpace CStarAlgebra ComplexOrder

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

namespace LowSpectrum

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable (B : X →L[ℂ] X) (a : ℝ)

def polynomial : X →L[ℂ] X := a • (B * B) - B

def positivePart : X →L[ℂ] X := (polynomial B a)⁺

def low : Submodule ℂ X := LinearMap.range (positivePart B a).toLinearMap

variable (hB : B.IsPositive)

include hB

lemma polynomial_self : IsSelfAdjoint (polynomial B a) := by
  have h := hB.isSelfAdjoint
  unfold polynomial
  unfold IsSelfAdjoint at *
  simp only [star_sub,star_smul,star_trivial,star_mul,h]

omit [CompleteSpace X] in
lemma polynomial_value (x : X) :
    (⟪x,polynomial B a x⟫_ℂ).re = a * ‖B x‖^2 - (⟪x,B x⟫_ℂ).re := by
  have hs : ⟪x,B (B x)⟫_ℂ = ⟪B x,B x⟫_ℂ := (hB.isSymmetric x _).symm
  change (⟪x, a • B (B x) - B x⟫_ℂ).re = _
  rw [inner_sub_right,Complex.sub_re,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,hs]
  change ((↑a : ℂ) * ⟪B x,B x⟫_ℂ).re - _ = _
  rw [Complex.re_ofReal_mul]
  exact congrArg (fun r => a*r - (⟪x,B x⟫_ℂ).re) (inner_self_eq_norm_sq (𝕜 := ℂ) _)



omit hB in
lemma invariant {x : X} (hx : x ∈ low B a) : B x ∈ low B a := by
  obtain ⟨y,rfl⟩ := hx
  have hc : Commute (polynomial B a) B := by
    unfold polynomial Commute SemiconjBy
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_assoc]
  have hc' : Commute (polynomial B a)⁺ B := hc.cfcₙ_real _
  exact ⟨B y,DFunLike.congr_fun hc'.eq y⟩

lemma polynomial_nonpos {x : X} (hx : positivePart B a x = 0) :
    (⟪x,polynomial B a x⟫_ℂ).re ≤ 0 := by
  let A := polynomial B a
  have he : A x = A⁺ x - A⁻ x := DFunLike.congr_fun (CFC.posPart_sub_negPart A
    (polynomial_self B a hB)).symm x
  change (⟪x,A x⟫_ℂ).re ≤ 0
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)
  rw [he,show A⁺ x = 0 from hx,zero_sub,inner_neg_right,Complex.neg_re,neg_nonpos]
  exact hp.re_inner_nonneg_right x

lemma polynomial_pos {x : X} (hx : x ∈ low B a) (hne : x ≠ 0) :
    0 < (⟪x,polynomial B a x⟫_ℂ).re := by
  let A := polynomial B a
  obtain ⟨y,hy⟩ := hx
  change A⁺ y = x at hy
  have hzero : A⁻ x = 0 := by
    rw [← hy]
    exact DFunLike.congr_fun (CFC.negPart_mul_posPart A) y
  have he : A x = A⁺ x - A⁻ x := DFunLike.congr_fun (CFC.posPart_sub_negPart A
    (polynomial_self B a hB)).symm x
  let S := CFC.sqrt A⁺
  have hS : ∀ x y, ⟪S x,y⟫_ℂ = ⟪x,S y⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A⁺)).isSymmetric
  have hSS (z) : S (S z) = A⁺ z := DFunLike.congr_fun
    (CFC.sqrt_mul_sqrt_self A⁺ (CFC.posPart_nonneg A)) z
  have hn : S x ≠ 0 := by
    intro h
    have h' := hS (S y) x
    rw [hSS,hy,h,inner_zero_right,inner_self_eq_zero] at h'
    exact hne h'
  change 0 < (⟪x,A x⟫_ℂ).re
  rw [he,hzero,sub_zero,← hSS,← hS]
  exact lt_of_lt_of_eq (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)) (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

omit hB in
lemma low_kernel {x : X} (hx : x ∈ (low B a)ᗮ) : positivePart B a x = 0 := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg (polynomial B a))
  have h : ⟪positivePart B a (positivePart B a x),x⟫_ℂ = 0 :=
    hx _ ⟨positivePart B a x,rfl⟩
  erw [hp.isSymmetric,inner_self_eq_zero] at h
  exact h

end LowSpectrum

namespace LocalizedGap

open LowSpectrum

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

abbrev block := low H.B (H.c+G.level)

/-- Taking the six localized overlaps after applying the inverse is injective
on the whole positive spectral range, prior to assuming finite dimension. -/
def overlapMap : G.block g H →ₗ[ℂ] (Labels → ℂ) where
  toFun x π := ⟪G.trialWave g π,H.B x⟫_ℂ
  map_add' x y := by ext i : 1; simp [inner_add_right]
  map_smul' a y := by ext i : 1; simp [inner_smul_right]

theorem overlap_injective (hD : 384*G.R ≤ D) : Function.Injective (G.overlapMap g H) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra hne
  have hn : (x : HeatSpace) ≠ 0 := fun h => hne (Subtype.ext h)
  have hp := polynomial_pos H.B (H.c+G.level) H.positive x.property hn
  rw [polynomial_value _ _ H.positive] at hp
  obtain ⟨du,l,hu,he⟩ := H.solves x
  have hq := H.form_identity (U := H.B x) (F := x) .rfl hu
    (ae_of_all _ fun y => (he y).symm)
  have ho (π : Labels) : (∫ y, ⟪G.trial.product g π y,H.B x y⟫_ℂ) = 0 := by
    rw [← inner_eq_integral_of_ae (G.trialWave_ae g π) (Filter.EventuallyEq.rfl
      (f := ⇑(H.B x)))]
    exact congrFun hx π
  have hb := G.off_products g hD hu.hasH1Gradient ho
  have hm : (∫ y, ‖H.B x y‖^2) = ‖H.B x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hm] at hb
  linarith

def trialMap : (Labels → ℂ) →ₗ[ℂ] G.block g H :=
  (positivePart H.B (H.c+G.level)).toLinearMap.rangeRestrict.comp (G.sourceMap g H)

theorem trial_injective (hD : 384*G.R ≤ D) : Function.Injective (G.trialMap g H) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hne
  have h0 : positivePart H.B (H.c+G.level) (G.sourceMap g H a) = 0 :=
    congrArg Subtype.val ha
  have hp := polynomial_nonpos _ _ H.positive h0
  rw [polynomial_value _ _ H.positive] at hp
  exact (G.sourceMap_below g H hD a hne).not_ge (sub_nonpos.mp hp)

theorem block_finite (hD : 384*G.R ≤ D) : FiniteDimensional ℂ (G.block g H) :=
  FiniteDimensional.of_injective _ (G.overlap_injective g H hD)

/-- The exact spatial low subspace has dimension six, counting multiplicities. -/
theorem block_count (hD : 384*G.R ≤ D) : Module.finrank ℂ (G.block g H) = 6 := by
  have := G.block_finite g H hD
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective (G.overlap_injective g H hD))
    (LinearMap.finrank_le_finrank_of_injective (G.trial_injective g H hD))
  exact he.trans (by simp [Labels,Fintype.card_perm,Nat.factorial])

theorem block_invariant (v : HeatSpace) (hv : v ∈ G.block g H) : H.B v ∈ G.block g H :=
  invariant H.B (H.c + G.level) hv

theorem block_symmetric :
    (H.B.toLinearMap.restrict (G.block_invariant g H)).IsSymmetric :=
  H.positive.isSymmetric.restrict_invariant _

theorem off_block {x : HeatSpace} (hx : x ∈ (G.block g H)ᗮ) :
    (H.c + G.level) * ‖H.B x‖^2 ≤ (⟪x,H.B x⟫_ℂ).re := by
  have h := polynomial_nonpos _ _ H.positive (low_kernel H.B (H.c + G.level) hx)
  rw [polynomial_value _ _ H.positive] at h
  exact sub_nonpos.mp h

end LocalizedGap

end MolecularGround.Fractional.Trimer
