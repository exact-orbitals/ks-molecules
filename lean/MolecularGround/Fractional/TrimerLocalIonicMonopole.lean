module

public import MolecularGround.MainDefinitions

/-! Local clipped spectator monopoles, with error in the distance to the occupied site. -/

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Reciprocation after clipping at a positive distance is globally Lipschitz. -/
theorem clippedInverse_sub_le {d : ℝ} (hd : 0 < d) (s t : ℝ) :
    |1 / max s d - 1 / max t d| ≤ |s - t| / d ^ 2 := by
  have hsd : 0 < max s d := hd.trans_le (le_max_right _ _)
  have htd : 0 < max t d := hd.trans_le (le_max_right _ _)
  have hp : 0 < max s d * max t d := mul_pos hsd htd
  have hprod : d ^ 2 ≤ max s d * max t d := by
    simpa [pow_two] using
      mul_le_mul (le_max_right s d) (le_max_right t d) hd.le hsd.le
  rw [show 1 / max s d - 1 / max t d = (max t d - max s d) / (max s d * max t d) by
    field_simp [hsd.ne', htd.ne'], abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right ((abs_sub_comm _ _).trans_le
      (abs_max_sub_max_le_abs s t d)) hp.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hd) hprod)

/-- Clipped electron repulsion recovers the occupied-site monopole with an
error controlled by displacement from that site. -/
theorem occupiedSiteMonopole {d : ℝ} (hd : 0 < d) (x y a : R3)
    (ha : d ≤ ‖x - a‖) :
    |1 / max ‖x - y‖ d - 1 / ‖x - a‖| ≤ ‖y - a‖ / d ^ 2 := by
  have hdist := abs_norm_sub_norm_le (x - y) (x - a)
  rw [show x - y - (x - a) = -(y - a) by abel, norm_neg] at hdist
  have h := (clippedInverse_sub_le hd ‖x - y‖ ‖x - a‖).trans
    (div_le_div_of_nonneg_right hdist (sq_nonneg d))
  simpa only [max_eq_left ha] using h

/-- Cancelling the two occupied monopoles leaves the vacancy monopole and the
sum of the two spectator displacements. -/
theorem vacancyMonopole_lower {d : ℝ} (hd : 0 < d) (x : R3)
    (y a : Fin 2 → R3) (vacancy : R3)
    (ha : ∀ j, d ≤ ‖x - a j‖) (hv : d ≤ ‖x - vacancy‖) :
    -(1 / d) - (∑ j, ‖y j - a j‖) / d ^ 2 ≤
      -(1 / ‖x - vacancy‖) +
        ∑ j, (1 / max ‖x - y j‖ d - 1 / ‖x - a j‖) := by
  have hsum := Finset.sum_le_sum fun (j : Fin 2) (_ : j ∈ Finset.univ) =>
    (abs_le.mp (occupiedSiteMonopole hd x (y j) (a j) (ha j))).1
  have hdist := one_div_le_one_div_of_le hd hv
  rw [Finset.sum_neg_distrib, ← Finset.sum_div] at hsum
  linarith

/-- The same bounded nonnegative defect for any choice of the vacancy.
The nuclear sum is independent of how the three centers are ordered. -/
def vacancyDeficit (d : ℝ) (x : R3) (a : Fin 2 → R3) (v : R3)
    (y : Fin 2 → R3) : ℝ :=
  max 0 ((1 / ‖x - v‖ - 1 / d) +
    ∑ j, (1 / ‖x - a j‖ - 1 / max ‖x - y j‖ d))

theorem vacancyDeficit_bounds {d : ℝ} (hd : 0 < d) (x : R3)
    (y a : Fin 2 → R3) (v : R3) (ha : ∀ j, d ≤ ‖x - a j‖)
    (hv : d ≤ ‖x - v‖) :
    0 ≤ vacancyDeficit d x a v y ∧
      vacancyDeficit d x a v y ≤ 2 / d ∧
      vacancyDeficit d x a v y ≤ (∑ j, ‖y j - a j‖) / d ^ 2 := by
  unfold vacancyDeficit
  refine ⟨le_max_left _ _, max_le (by positivity) ?_, max_le (by positivity) ?_⟩
  · have hs (j : Fin 2) :
        1 / ‖x - a j‖ - 1 / max ‖x - y j‖ d ≤ 1 / d :=
      (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le hd (ha j))
    simp only [Fin.sum_univ_two]
    have hnonpos : 1 / ‖x - v‖ - 1 / d ≤ 0 :=
      sub_nonpos.mpr (one_div_le_one_div_of_le hd hv)
    calc
      _ ≤ 0 + (1 / d + 1 / d) := add_le_add hnonpos (add_le_add (hs 0) (hs 1))
      _ = 2 / d := by ring
  · have h := vacancyMonopole_lower hd x y a v ha hv
    simp only [Fin.sum_univ_two] at h ⊢
    linarith

/-- A compact vacancy approximation can be used in the deficit integral with
only the squared (L^2) approximation error. -/
theorem vacancyDeficit_sq_split {d : ℝ} (hd : 0 < d) (x : R3)
    (y a : Fin 2 → R3) (v : R3) (ha : ∀ j, d ≤ ‖x - a j‖)
    (hv : d ≤ ‖x - v‖) (u w : ℂ) :
    vacancyDeficit d x a v y * ‖u‖ ^ 2 ≤
      (2 / d ^ 2) * ((∑ j, ‖y j - a j‖) * ‖w‖ ^ 2) + (4 / d) * ‖u - w‖ ^ 2 := by
  obtain ⟨hpos, hbounded, hlocal⟩ := vacancyDeficit_bounds hd x y a v ha hv
  have htri : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := by
    calc
      ‖u‖ = ‖w + (u - w)‖ := by rw [add_comm w, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hsq : ‖u‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 + ‖u - w‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg u) htri 2).trans
      (by nlinarith only [sq_nonneg (‖w‖ - ‖u - w‖)])
  calc
    _ ≤ vacancyDeficit d x a v y * (2 * (‖w‖ ^ 2 + ‖u - w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq hpos
    _ ≤ 2 * (((∑ j, ‖y j - a j‖) / d ^ 2) * ‖w‖ ^ 2 +
      (2 / d) * ‖u - w‖ ^ 2) := by
      rw [mul_left_comm, mul_add]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hlocal (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hbounded (sq_nonneg _))) (by norm_num)
    _ = _ := by ring

/-- The fixed spectator gap absorbs the mixed low/high matrix element of the
clipped Coulomb operator while preserving the order of the monopole error. -/
theorem absorbVacancyMix {d δ l h : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hfar : 4 / δ ≤ d) :
    δ * h ^ 2 - (2 / d) * h ^ 2 - (4 / d) * l * h ≥
      -(8 / δ / d ^ 2) * l ^ 2 := by
  have hδd : 4 ≤ d * δ := (div_le_iff₀ hδ).mp hfar
  have hsize : 2 / d ≤ δ / 2 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hδd]
  have hsq : 0 ≤ (δ / 2) * (h - (4 / (δ * d)) * l) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have heq : (δ / 2) * (h - (4 / (δ * d)) * l) ^ 2 =
      (δ / 2) * h ^ 2 - (4 / d) * l * h + (8 / δ / d ^ 2) * l ^ 2 := by
    field_simp [hδ.ne', hd.ne']
    ring
  rw [heq] at hsq
  nlinarith only [hsq, mul_le_mul_of_nonneg_right hsize (sq_nonneg h)]

/-- Spectator-form lower bound from the retained monopole estimate on the
exact low block and the fixed gap on its complement. -/
theorem vacancyForm_lower {d δ C I l h q : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hfar : 4 / δ ≤ d) (hC : 0 ≤ C)
    (hq : I * (l ^ 2 + h ^ 2) + δ * h ^ 2 - (1/d + C/d ^ 2) * l ^ 2 -
      (2/d) * h ^ 2 - (4/d) * l * h ≤ q) :
    (I - 1/d - (C + 8/δ) / d ^ 2) * (l ^ 2 + h ^ 2) ≤ q := by
  have hmix := absorbVacancyMix (l := l) (h := h) hd hδ hfar
  have hCl : 0 ≤ (1/d + (C + 8/δ) / d ^ 2) * h ^ 2 := by positivity
  have hc : (C + 8/δ) / d ^ 2 = C / d ^ 2 + 8/δ/d ^ 2 := add_div _ _ _
  rw [hc] at hCl ⊢
  nlinarith only [hq, hmix, hCl]

end MolecularGround.Fractional.ReciprocalCrossing
