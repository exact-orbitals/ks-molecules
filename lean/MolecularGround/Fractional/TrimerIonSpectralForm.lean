module

public import MolecularGround.Fractional.TrimerIonSpectralBlock

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.IonProductGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : IonProductGap) (H : IonResolvent g.molecule)

/-- The polynomial estimate controls the real resolvent pairing on the high block. -/
theorem high_pair_bound {W : IonSpace} (hW : W ∈ (G.block g H)ᗮ) :
    (H.c - 1 + G.margin) * (⟪W,H.B W⟫_ℂ).re ≤ ‖W‖^2 := by
  let a := H.c - 1 + G.margin
  have ha : 0 < a := by dsimp [a]; linarith [H.c_le, G.margin_pos]
  have he : (⟪W,H.B W⟫_ℂ).re ≤ ‖W‖ * ‖H.B W‖ := by
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm W (H.B W))
  have hnorm : a * ‖H.B W‖ ≤ ‖W‖ := by
    by_cases hz : ‖H.B W‖ = 0
    · simp [hz]
    apply (mul_le_mul_iff_right₀ ((norm_nonneg _).lt_of_ne' hz)).1
    calc
      _ = a * ‖H.B W‖^2 := by ring
      _ ≤ (⟪W,H.B W⟫_ℂ).re := G.off_block g H hW
      _ ≤ ‖H.B W‖ * ‖W‖ := he.trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_left he ha.le).trans
    (calc
      _ = ‖W‖*(a*‖H.B W‖) := by ring
      _ ≤ ‖W‖*‖W‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = _ := by ring)

/-- A resolvent test gives the complementary form bound on H¹, including
vectors outside the operator domain. -/
theorem high_form_bound {E : ℝ} (hEc : 0 ≤ E+H.c)
    (hmin : ∀ (u : Config 2 → ℂ) (du : Fin 2 × Fin 3 → Config 2 → ℂ), HasH1Gradient u du → E * (∫ y, ‖u y‖^2) ≤ energyForm g.molecule u du)
    {W : IonSpace} {dW : Fin 2 × Fin 3 → Config 2 → ℂ} (hW : HasH1Gradient W dW)
    (horth : W ∈ (G.block g H)ᗮ) :
    (-1+G.margin) * ‖W‖^2 ≤ energyForm g.molecule W dW := by
  let a := H.c - 1 + G.margin
  have ha : 0 < a := by dsimp [a]; linarith [H.c_le, G.margin_pos]
  obtain ⟨dv,l,hv,he⟩ := H.solves W
  have ht := hv.clm (complexMult (a : ℂ))
  have hshift : g.molecule.shifted (-H.c) (fun y => complexMult (a : ℂ) (H.B W y))
      (fun y => complexMult (a : ℂ) (l y)) =ᵐ[volume] (fun y => a • W y) := by
    refine ae_of_all _ fun y => ?_
    convert congrArg (complexMult (a : ℂ)) (he y) using 1
    · simp [Molecule.shifted, complexMult]
      ring
    · simp [complexMult]
  have hT := ion_shifted_energy_sub_of_source ht hshift (hW.memLp.const_smul a) hW
  have hz := hW.sub ht.hasH1Gradient
  have h0 := hmin _ _ hz
  have hnon := mul_nonneg hEc (integral_nonneg (μ := (volume : Measure (Config 2))) (fun y => sq_nonneg ‖W y - complexMult (a : ℂ) (H.B W y)‖))
  have hmass : (∫ y, ‖W y‖^2) = ‖W‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hpair := IonResolvent.re_pair (F := W) (U := H.B W) .rfl .rfl
  have hp : (∫ y, ⟪a • W y,W y+W y-complexMult (a : ℂ) (H.B W y)⟫_ℝ) =
      2*a*‖W‖^2 - a^2 * (⟪W,H.B W⟫_ℂ).re := by
    have hwv := integrable_inner_of_memLp hW.memLp hv.hasH1Gradient.memLp
    rw [hpair, ← hmass, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hW.integrable_sq.const_mul _) (hwv.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hm : complexMult (a : ℂ) (H.B W y) = a • H.B W y := by
      simp [complexMult]
    dsimp only
    rw [hm, real_inner_smul_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [hp, hmass] at hT
  have hB := G.high_pair_bound g H horth
  have hBa := mul_le_mul_of_nonneg_left hB ha.le
  change a * (⟪W,H.B W⟫_ℂ).re ≤ ‖W‖^2 at hB
  change a * (a * (⟪W,H.B W⟫_ℂ).re) ≤ a * ‖W‖^2 at hBa
  dsimp only [a] at hT hBa
  nlinarith only [hT,h0,hnon,hBa]

end MolecularGround.Fractional.Trimer.IonProductGap
