module

public import MolecularGround.Fractional.TrimerMovingDeficit
public import MolecularGround.Fractional.TrimerIonicDeficitTransfer

/-! The exact ionic low block inherits the compact-vacancy weighted bound. -/

open Filter MeasureTheory Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.IonProductGap

open AtomicProfile

theorem low_deficit_bound {D A K κ : ℝ} (g : EquilateralTrimer D)
    (T : AtomicTrial (D/8) K) (hD : 0 < D) (hT : Accurate T A)
    (hsmall : κ / D ^ 2 ≤ 1)
    {d : ℝ} {x : R3} (hd : 0 < d) (hdD : d ≤ D ^ 4)
    (hx : ∀ i, d ≤ ‖x - g.position i‖)
    (u : IonSpace) (c : (Fin 2 ↪ Fin 3) → ℂ)
    (happrox : ‖(∑ a, c a • movingWave g T a) - u‖ ≤ (κ / D ^ 2) * ‖u‖) :
    Integrable (fun y => movingDeficit g d x y * ‖u y‖ ^ 2) ∧
    (∫ y, movingDeficit g d x y * ‖u y‖ ^ 2) ≤
      ((16 * (8 * π) ^ 2 + 4 * κ ^ 2) / d ^ 2) * ‖u‖ ^ 2 := by
  let w : IonSpace := ∑ a, c a • movingWave g T a
  let b := movingDeficit g d x
  let a : Fin 2 ↪ Fin 3 := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  have hb : AEStronglyMeasurable b volume := (movingDeficit_measurable g d x).aestronglyMeasurable
  have hb0 : ∀ᵐ y, 0 ≤ b y :=
    ae_of_all _ fun y => (movingDeficit_bounds g hd hx a y).1
  have hbM : ∀ᵐ y, b y ≤ 2 / d :=
    ae_of_all _ fun y => (movingDeficit_bounds g hd hx a y).2.1
  refine ⟨integrable_weighted_sq (Lp.memLp u) hb hb0 hbM, ?_⟩
  have hW := (moving_deficit_bound g T hD hT hd hx c).2
  have htr := weighted_sq_transfer (Lp.memLp u) (Lp.memLp w) hb hb0 hbM
  have hE : (∫ y, ‖u y - w y‖ ^ 2) = ‖w - u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub w u] with y hy
    rw [hy, Pi.sub_apply, norm_sub_rev]
  rw [hE] at htr
  have hWn : ‖w‖ ≤ 2 * ‖u‖ := by
    have hrel := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
    have hdiff := norm_sub_norm_le w u
    linarith
  have hWsq : ‖w‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hWn 2).trans_eq (by ring)
  have hEsq := pow_le_pow_left₀ (norm_nonneg _) happrox 2
  have hratio : d / D ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr hdD
  have hEs : (2 * (2 / d)) * ‖w - u‖ ^ 2 ≤ (4 * κ ^ 2 / d ^ 2) * ‖u‖ ^ 2 := by
    calc
      _ ≤ (2 * (2 / d)) * ((κ / D ^ 2) * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hEsq (by positivity)
      _ = (d / D ^ 4) * ((4 * κ ^ 2 / d ^ 2) * ‖u‖ ^ 2) := by
        field_simp [hd.ne', hD.ne']
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hratio
  calc
    _ ≤ 2 * ((2 * (8 * π) ^ 2 / d ^ 2) * ‖w‖ ^ 2) +
        (4 * κ ^ 2 / d ^ 2) * ‖u‖ ^ 2 :=
      htr.trans (add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num)) hEs)
    _ ≤ 2 * ((2 * (8 * π) ^ 2 / d ^ 2) * (4 * ‖u‖ ^ 2)) +
        (4 * κ ^ 2 / d ^ 2) * ‖u‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- A uniform defect constant for the exact low block throughout the
matching region, for distances up to (D^4). -/
theorem eventually_low_deficit_bound :
    ∃ G : IonProductGap, ∀ A : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : IonResolvent g.molecule)
        {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      ∀ {d : ℝ} {x : R3}, 0 < d → d ≤ D ^ 4 →
        (∀ i, d ≤ ‖x - g.position i‖) → ∀ z : G.block g H,
        let u : IonSpace := z
        Integrable (fun y => movingDeficit g d x y * ‖u y‖ ^ 2) ∧
          (∫ y, movingDeficit g d x y * ‖u y‖ ^ 2) ≤ (C / d ^ 2) * ‖u‖ ^ 2 := by
  obtain ⟨G, hG⟩ := exists_moving_block
  refine ⟨G, fun A => ?_⟩
  let κ := 12 * G.movingConstant A
  refine ⟨16 * (8 * π) ^ 2 + 4 * κ ^ 2, by positivity, ?_⟩
  filter_upwards [hG A, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop κ]
    with D hD h1 hκ g H K T hT d x hd hdD hx z
  have hp : 0 < D := by linarith
  have hsmall : κ / D ^ 2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hp)).mpr
    nlinarith
  obtain ⟨c, _, hc⟩ := (hD g H T hT).2 z
  have happrox : ‖(∑ a, c a • movingWave g T a) - (z : IonSpace)‖ ≤
      (κ / D ^ 2) * ‖(z : IonSpace)‖ := by
    refine hc.trans_eq ?_
    change 12 * ‖(z : IonSpace)‖ * (G.movingConstant A / D ^ 2) =
      (κ / D ^ 2) * ‖(z : IonSpace)‖
    dsimp [κ]
    ring
  exact low_deficit_bound g T hp hT hsmall hd hdD hx z c happrox

/-- The physical tagged interaction dominates the clipped vacancy expression
away from the null set of spectator collisions. -/
theorem tagEnergy_lower_movingDeficit {D d : ℝ} (g : EquilateralTrimer D)
    (X : Config 1) (hd : 0 < d) :
    ∀ᵐ y : Config 2, -(1 / d) - movingDeficit g d (pos X 0) y ≤
      g.molecule.tagEnergy X y := by
  filter_upwards [ae_all_iff.mpr fun j : Fin 2 => (isRelative_posL j).ae_ne (pos X 0)]
    with y hy
  have hP : (∑ j : Fin 2, 1 / max ‖pos X 0 - pos y j‖ d) ≤
      ∑ j : Fin 2, 1 / ‖pos X 0 - pos y j‖ := by
    refine Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le ?_ (le_max_left _ _)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp (hy j)).symm)
  have hM := le_max_right (0 : ℝ)
    ((∑ i, 1 / ‖pos X 0 - g.position i‖) - 1 / d -
      ∑ j : Fin 2, 1 / max ‖pos X 0 - pos y j‖ d)
  unfold movingDeficit
  simp only [Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    lt_self_iff_false, ite_false, add_zero]
  simp only [EquilateralTrimer.molecule, one_mul]
  change _ ≤ (∑ j : Fin 2, 1 / ‖pos X 0 - pos y j‖) -
    ∑ i : Fin 3, 1 / ‖pos X 0 - g.position i‖
  linarith only [hP, hM]

end MolecularGround.Fractional.Trimer.IonProductGap
