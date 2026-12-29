module

public import MolecularGround.Fractional.TrimerOddDirichlet

/-! The polarized odd form equation is the ordinary distributional
zero equation, by reflection of compact tests. -/

open Filter MeasureTheory
open scoped ContDiff Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private theorem laplacian_add_right {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (a x : R3) :
    Δ (fun y => f (y + a)) x = Δ f (x + a) := by
  have he (i : Fin 3) (v : R3 → ℝ) : partialDeriv i (fun y => v (y + a)) =
      fun y => partialDeriv i v (y + a) := by
    funext y
    rw [partialDeriv, fderiv_comp_add_right, ← partialDeriv]
  have hf' : ContDiff ℝ ∞ (fun y => f (y + a)) := hf.comp (contDiff_id.add contDiff_const)
  simp only [laplacian_eq_sum_partialDeriv hf', laplacian_eq_sum_partialDeriv hf, he]

private theorem laplacian_mirror {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : R3) :
    Δ (f ∘ g.reflect) x = Δ f (g.reflect x) := by
  let L := g.mirrorDirection
  let b := g.position 2 - L (g.position 1)
  have h : g.reflect = fun y => L y + b := by
    funext y
    dsimp only [L, b]
    rw [g.reflect_affine_forGradient, map_sub]
    abel
  rw [h]
  change Δ (fun y => (fun z => f (z + b)) (L y)) x = Δ f (L x + b)
  have hf' : ContDiff ℝ ∞ (fun z => f (z + b)) := hf.comp (contDiff_id.add contDiff_const)
  rw [laplacian_comp_isometry L hf', laplacian_add_right hf]

private theorem locIntegrable_vmul {v w : R3 → ℝ} {dw : Fin 3 → R3 → ℝ}
    (hv : LocallyIntegrable v volume) (hw : IsLocalH1 Set.univ w dw) :
    LocallyIntegrable (fun x => 2 * (v x * w x)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  change Integrable (fun x => 2 * (v x * w x)) (volume.restrict K)
  refine (((hv.integrableOn_isCompact hK).smul_of_top_right
    (hw.bounded K (Set.subset_univ K) hK)).const_mul 2).congr (ae_of_all _ fun x => ?_)
  change 2 * (w x * v x) = 2 * (v x * w x)
  ring

/-- An odd `H¹` function satisfying the zero-energy form equation on
compact odd tests satisfies the zero equation on every compact test. -/
theorem weakLaplacian_of_odd_zero_pairing {v w : R3 → ℝ} {dw : Fin 3 → R3 → ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (hV : LocallyIntegrable v volume)
    (hw : HasH1Gradient w dw) (hwb : LocallyMemLp Set.univ w ∞)
    (hOdd : ∀ x, w (g.reflect x) = -w x)
    (hPair : ∀ η : R3 → ℝ, IsTest η → (∀ x, η (g.reflect x) = -η x) →
      ∫ x, formDensity v 0 η (fun i => partialDeriv i η) w dw x = 0) :
    IsWeakLaplacian w (fun x => 2 * (v x * w x)) := by
  have hwL := IsLocalH1.of_hasH1Gradient hw hwb
  have hW := hw.memLp.locallyIntegrable one_le_two
  let l : R3 → ℝ := fun x => 2 * (v x * w x)
  have hl : LocallyIntegrable l volume := locIntegrable_vmul hV hwL
  refine ⟨hl, fun η hη => ?_⟩
  let rη : R3 → ℝ := η ∘ g.reflect
  let a : R3 → ℝ := g.oddDirichletTest η
  have hrη : IsTest rη := ⟨hη.smooth.comp g.mirror_contDiff,
    hη.compact.comp_homeomorph g.oneBodyMirror.toHomeomorph⟩
  have ha := g.oddDirichletTest_isTest hη
  have hEq := hPair a ha (g.oddDirichletTest_isOdd η)
  have hG := (integral_formDensity hV 0 (IsLocalH1.of_contDiff ha.smooth) ha.compact hwL).2
  rw [hEq, zero_mul, sub_zero] at hG
  have hByParts : (∫ x, Δ a x * w x) = -∫ x, ∑ i, partialDeriv i a x * dw i x := by
    have hi (i : Fin 3) := ((ha.partialDeriv i).partialDeriv i).integrable_mul hW
    have hj (i : Fin 3) := (ha.partialDeriv i).integrable_mul
      ((hw.memLp_gradient i).locallyIntegrable one_le_two)
    have hSmooth : ContDiff ℝ ∞ a := ha.smooth
    simp only [laplacian_eq_sum_partialDeriv hSmooth, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hi i, integral_finsetSum _ fun i _ => hj i,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hw.weak _ (ha.partialDeriv i) i
  have hPa : (∫ x, Δ a x * w x) = ∫ x, a x * l x := by
    rw [hByParts]
    have hEq' : (∫ x, a x * l x) = 2 * ∫ x, v x * (a x * w x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [l]; ring)
    rw [hEq']
    linarith
  have hep (x : R3) : Δ a x = Δ η x - Δ rη x :=
    ContDiffAt.laplacian_sub (hη.smooth.contDiffAt.of_le (by simp)) (hrη.smooth.contDiffAt.of_le (by simp))
  have hDen (x : R3) : a x = η x - rη x := rfl
  have hIn : (∫ x, Δ η x * w x) - (∫ x, Δ rη x * w x) = (∫ x, η x * l x) - (∫ x, rη x * l x) := by
    simp_rw [hep, hDen, sub_mul] at hPa
    rwa [integral_sub (hη.laplacian.integrable_mul hW) (hrη.laplacian.integrable_mul hW),
      integral_sub (hη.integrable_mul hl) (hrη.integrable_mul hl)] at hPa
  have mk := g.oneBodyMirror_measurePreserving
  have emb := g.oneBodyMirror.toHomeomorph.measurableEmbedding
  have hk : (∫ x, Δ rη x * w x) = -(∫ x, Δ η x * w x) := by
    rw [← mk.integral_comp emb (fun x => Δ rη x * w x), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change Δ rη (g.reflect x) * w (g.reflect x) = -(Δ η x * w x)
    rw [show Δ rη (g.reflect x) = Δ η x from
      (g.laplacian_mirror hη.smooth (g.reflect x)).trans (by rw [g.reflect_involutive]), hOdd, mul_neg]
  have hp : (∫ x, rη x * l x) = -(∫ x, η x * l x) := by
    rw [← mk.integral_comp emb (fun x => rη x * l x), ← integral_neg]
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    change v (g.reflect x) = v x at hx
    change η (g.reflect (g.reflect x)) * (2 * (v (g.reflect x) * w (g.reflect x))) =
      -(η x * (2 * (v x * w x)))
    rw [g.reflect_involutive, hx, hOdd]
    ring
  rw [hk, hp] at hIn
  have hEq' : (∫ x, Δ η x * w x) = ∫ x, η x * l x := by linarith
  convert hEq' using 1 <;> apply integral_congr_ae <;> exact ae_of_all _ (fun _ => mul_comm _ _)

end MolecularGround.Fractional.EquilateralTrimer
