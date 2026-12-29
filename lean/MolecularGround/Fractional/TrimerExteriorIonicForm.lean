module

public import MolecularGround.Fractional.TrimerUniformIonHardy

/-! Sharp monopole from the exterior ionic block form. -/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The nonnegative deficit of one Coulomb repulsion clipped at its
monopole value. -/
def clippedRepulsionDeficit (x y : R3) : ℝ :=
  1 / ‖x‖ - min (1 / ‖x‖) (1 / ‖x - y‖)

theorem clippedRepulsionDeficit_bounds {x : R3} (hx : 0 < ‖x‖) (y : R3) :
    0 ≤ clippedRepulsionDeficit x y ∧
      clippedRepulsionDeficit x y ≤ 1 / ‖x‖ ∧
      clippedRepulsionDeficit x y ≤ ‖y‖ / ‖x‖ ^ 2 := by
  let r := ‖x‖
  let d := ‖x - y‖
  unfold clippedRepulsionDeficit
  change 0 ≤ 1 / r - min (1 / r) (1 / d) ∧
    1 / r - min (1 / r) (1 / d) ≤ 1 / r ∧
      1 / r - min (1 / r) (1 / d) ≤ ‖y‖ / r ^ 2
  refine ⟨sub_nonneg.mpr (min_le_left _ _),
    sub_le_self _ (le_min (by positivity) (by positivity)), ?_⟩
  by_cases hd : d = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd)
    have hy : ‖y‖ = r := by rw [← hxy]
    rw [hd, div_zero, min_eq_right (by positivity), sub_zero, hy]
    apply le_of_eq
    field_simp [hx.ne']
  · have hd₀ : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    by_cases hrd : r ≤ d
    · rw [min_eq_right (one_div_le_one_div_of_le hx hrd)]
      have htri : d - r ≤ ‖y‖ := by
        have h := norm_sub_le x y
        linarith
      rw [show 1 / r - 1 / d = (d - r) / (r * d) by field_simp [show r ≠ 0 from hx.ne', hd]]
      calc
        _ ≤ ‖y‖ / (r * d) := div_le_div_of_nonneg_right htri (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hx)
          (by nlinarith only [mul_le_mul_of_nonneg_left hrd hx.le])
    · rw [min_eq_left (one_div_le_one_div_of_le hd₀ (le_of_not_ge hrd)), sub_self]
      positivity

private theorem nuclearInverse_bound {x R : R3} (hx : 0 < ‖x‖)
    (hR : ‖R‖ ≤ ‖x‖ / 2) :
    1 / ‖x - R‖ ≤ 1 / ‖x‖ + 2 * ‖R‖ / ‖x‖ ^ 2 := by
  let r := ‖x‖
  let d := ‖x - R‖
  have htri : r - ‖R‖ ≤ d := norm_sub_norm_le x R
  have h₂ : r / 2 ≤ d := by linarith
  have hd : 0 < d := (half_pos hx).trans_le h₂
  change 1 / d ≤ 1 / r + 2 * ‖R‖ / r ^ 2
  have he : 1 / d - 1 / r = (r - d) / (r * d) := by field_simp [hd.ne', show r ≠ 0 from hx.ne']
  have hl : (r - d) / (r * d) ≤ 2 * ‖R‖ / r ^ 2 := by
    calc
      _ ≤ ‖R‖ / (r * d) :=
        div_le_div_of_nonneg_right (by linarith only [htri]) (by positivity)
      _ ≤ ‖R‖ / (r * (r / 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left h₂ hx.le)
      _ = _ := by field_simp [hx.ne']
  linarith only [he, hl]

/-- Global clipped deficit for the two spectators of the same fixed tag. -/
def spectatorDeficit (X : Config 1) (y : Config 2) : ℝ :=
  ∑ j : Fin 2, clippedRepulsionDeficit (pos X 0) (pos y j)

theorem spectatorDeficit_bounds (X : Config 1) (hx : 0 < ‖pos X 0‖) (y : Config 2) :
    0 ≤ spectatorDeficit X y ∧
    spectatorDeficit X y ≤ 2 / ‖pos X 0‖ ∧
    spectatorDeficit X y ≤ (∑ j : Fin 2, ‖pos y j‖) / ‖pos X 0‖ ^ 2 := by
  unfold spectatorDeficit
  refine ⟨Finset.sum_nonneg fun j _ => (clippedRepulsionDeficit_bounds hx (pos y j)).1,
    ?_, ?_⟩
  · refine (Finset.sum_le_sum fun j _ => (clippedRepulsionDeficit_bounds hx (pos y j)).2.1).trans_eq ?_
    rw [Fin.sum_univ_two]
    ring
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => (clippedRepulsionDeficit_bounds hx (pos y j)).2.2

/-- The exact fixed-tag Coulomb energy is bounded below by the neutral
monopole, the inverse-square nuclear correction and the clipped deficit. -/
theorem tagEnergy_lower_clipped {mol : Molecule} (hCharge : totalCharge mol = 3)
    (X : Config 1) (hx : 0 < ‖pos X 0‖)
    (hNuc : ∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2)
    (y : Config 2) :
    let r := ‖pos X 0‖
    let B := ∑ a, mol.charge a * ‖mol.position a‖
    (-1 / r - 2 * B / r ^ 2 - spectatorDeficit X y) ≤ mol.tagEnergy X y := by
  intro r B
  have hN : (∑ a, mol.charge a * (1 / ‖pos X 0 - mol.position a‖)) ≤ 3 / r + 2 * B / r ^ 2 := by
    calc
      _ ≤ ∑ a, mol.charge a * (1 / r + 2 * ‖mol.position a‖ / r ^ 2) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (nuclearInverse_bound hx (hNuc a)) (mol.charge_pos a).le
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← div_mul_eq_mul_div, ← Finset.sum_mul]
        have hQ : (∑ a, mol.charge a) = 3 := hCharge
        rw [hQ]
        unfold B
        congr 1
        · ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hP : 2 / r - spectatorDeficit X y ≤ ∑ j : Fin 2, 1 / ‖pos X 0 - pos y j‖ := by
    unfold spectatorDeficit clippedRepulsionDeficit
    rw [Finset.sum_sub_distrib, Fin.sum_univ_two (f := fun _ : Fin 2 => 1 / ‖pos X 0‖)]
    have he : 2 / r - (1 / ‖pos X 0‖ + 1 / ‖pos X 0‖ -
        ∑ j : Fin 2, min (1 / ‖pos X 0‖) (1 / ‖pos X 0 - pos y j‖)) =
        ∑ j : Fin 2, min (1 / ‖pos X 0‖) (1 / ‖pos X 0 - pos y j‖) := by
      dsimp only [r]
      ring
    rw [he]
    exact Finset.sum_le_sum fun _ _ => min_le_right _ _
  simp only [Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    lt_self_iff_false, ite_false, add_zero]
  convert (sub_le_sub hP hN) using 1
  ring

/-- The defect paid by the low moment and the high spectral gap. The pointwise
two-term split leaves the coefficient of the monopole exactly one. -/
theorem spectatorDeficit_split {X : Config 1} (hx : 0 < ‖pos X 0‖)
    (y : Config 2) (v l h : ℂ) (hv : v = l + h) :
    spectatorDeficit X y * ‖v‖ ^ 2 ≤
      (2 / ‖pos X 0‖ ^ 2) * ((∑ j : Fin 2, ‖pos y j‖) * ‖l‖ ^ 2) +
        (4 / ‖pos X 0‖) * ‖h‖ ^ 2 := by
  let r := ‖pos X 0‖
  let M := ∑ j : Fin 2, ‖pos y j‖
  let A := spectatorDeficit X y
  have hA := spectatorDeficit_bounds X hx y
  have hV : ‖v‖ ^ 2 ≤ 2 * (‖l‖ ^ 2 + ‖h‖ ^ 2) := by
    rw [hv]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖l‖ - ‖h‖)])
  change A * ‖v‖ ^ 2 ≤ 2 / r ^ 2 * (M * ‖l‖ ^ 2) + 4 / r * ‖h‖ ^ 2
  calc
    _ ≤ A * (2 * (‖l‖ ^ 2 + ‖h‖ ^ 2)) := mul_le_mul_of_nonneg_left hV hA.1
    _ = 2 * (A * ‖l‖ ^ 2 + A * ‖h‖ ^ 2) := by ring
    _ ≤ 2 * ((M / r ^ 2) * ‖l‖ ^ 2 + (2 / r) * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hA.2.2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hA.2.1 (sq_nonneg _))) (by norm_num)
    _ = _ := by ring

/-- A fixed-tag exterior floor from a low/high decomposition of the same
physical spectator form. The low part is controlled by its first moment.
The high part is absorbed by a spectral floor with 4/r ≤ δ.
The formulation covers all spectator spin components together. -/
theorem exterior_ionicForm_of_lowHigh {mol : Molecule} (hCharge : totalCharge mol = 3)
    (X : Config 1) (hx : 0 < ‖pos X 0‖)
    (hNuc : ∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2)
    {ι : Type*} [Fintype ι]
    (u lo hi : ι → Config 2 → ℂ) (du : ι → Fin 2 × Fin 3 → Config 2 → ℂ)
    (hGrad : ∀ σ, HasH1Gradient (u σ) (du σ))
    (hSplit : ∀ σ, ∀ᵐ y, u σ y = lo σ y + hi σ y)
    (hHi : ∀ σ, MemLp (hi σ) 2 volume)
    {E δ L : ℝ}
    (hMomInt : ∀ σ, Integrable (fun y => (∑ j : Fin 2, ‖pos y j‖) * ‖lo σ y‖ ^ 2) volume)
    (hMoment : (∑ σ, ∫ y, (∑ j : Fin 2, ‖pos y j‖) * ‖lo σ y‖ ^ 2) ≤
      L * ∑ σ, ∫ y, ‖u σ y‖ ^ 2)
    (hGap : 4 / ‖pos X 0‖ ≤ δ)
    (hSpectral : E * (∑ σ, ∫ y, ‖u σ y‖ ^ 2) + δ * (∑ σ, ∫ y, ‖hi σ y‖ ^ 2) ≤
      ∑ σ, energyForm mol (u σ) (du σ)) :
    let r := ‖pos X 0‖
    let B := ∑ a, mol.charge a * ‖mol.position a‖
    (E - 1 / r - (2 * B + 2 * L) / r ^ 2) * (∑ σ, ∫ y, ‖u σ y‖ ^ 2) ≤
      (∑ σ, energyForm mol (u σ) (du σ)) +
        ∑ σ, ∫ y, mol.tagEnergy X y * ‖u σ y‖ ^ 2 := by
  let r := ‖pos X 0‖
  let B := ∑ a, mol.charge a * ‖mol.position a‖
  let b := -1 / r - 2 * B / r ^ 2
  let M := fun y : Config 2 => ∑ j : Fin 2, ‖pos y j‖
  have hTagInt (σ : ι) : Integrable (fun y => mol.tagEnergy X y * ‖u σ y‖ ^ 2) := by
    have hV := (tagMonopole_hardy hCharge X hx hNuc (hGrad σ)).1
    have hV' : MemLp (fun y => mol.tagEnergy X y • u σ y) 2 volume :=
      (hV.sub ((hGrad σ).memLp.const_smul (1 / r))).ae_eq (ae_of_all _ fun y => by
        simp [Pi.sub_apply, add_smul, r])
    exact (integrable_inner_of_memLp hV' (hGrad σ).memLp).congr
      (ae_of_all _ fun y => by simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])
  have hp (σ : ι) :
      b * (∫ y, ‖u σ y‖ ^ 2) - (2 / r ^ 2) * (∫ y, M y * ‖lo σ y‖ ^ 2) -
        (4 / r) * (∫ y, ‖hi σ y‖ ^ 2) ≤ ∫ y, mol.tagEnergy X y * ‖u σ y‖ ^ 2 := by
    have h1 := ((hGrad σ).memLp.integrable_norm_pow two_ne_zero).const_mul b
    have h2 := (hMomInt σ).const_mul (2 / r ^ 2)
    have h3 := ((hHi σ).integrable_norm_pow two_ne_zero).const_mul (4 / r)
    have hI := integral_mono_ae ((h1.sub h2).sub h3) (hTagInt σ) (by
      filter_upwards [hSplit σ] with y hY
      have hA := tagEnergy_lower_clipped hCharge X hx hNuc y
      have hB := spectatorDeficit_split hx y (u σ y) (lo σ y) (hi σ y) hY
      change b - spectatorDeficit X y ≤ mol.tagEnergy X y at hA
      change spectatorDeficit X y * ‖u σ y‖ ^ 2 ≤
        2 / r ^ 2 * (M y * ‖lo σ y‖ ^ 2) + 4 / r * ‖hi σ y‖ ^ 2 at hB
      simp only [Pi.sub_apply]
      linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg ‖u σ y‖), hB])
    have h12 : Integrable (fun y => b * ‖u σ y‖ ^ 2 -
        (2 / r ^ 2) * (M y * ‖lo σ y‖ ^ 2)) := h1.sub h2
    simp only [Pi.sub_apply] at hI
    rw [integral_sub h12 h3, integral_sub h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul] at hI
    exact hI
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hp σ
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hML := mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ 2 / r ^ 2)
  have hHigh := mul_le_mul_of_nonneg_right hGap
    (by positivity : 0 ≤ ∑ σ, ∫ y, ‖hi σ y‖ ^ 2)
  change (E - 1 / r - (2 * B + 2 * L) / r ^ 2) * (∑ σ, ∫ y, ‖u σ y‖ ^ 2) ≤ _
  change (2 / r ^ 2) * (∑ σ, ∫ y, M y * ‖lo σ y‖ ^ 2) ≤ _ at hML
  change (4 / r) * (∑ σ, ∫ y, ‖hi σ y‖ ^ 2) ≤ _ at hHigh
  let N := ∑ σ, ∫ y, ‖u σ y‖ ^ 2
  let Q := ∑ σ, ∫ y, ‖hi σ y‖ ^ 2
  let P := ∑ σ, ∫ y, M y * ‖lo σ y‖ ^ 2
  change (E - 1 / r - (2 * B + 2 * L) / r ^ 2) * N ≤ _
  change 2 / r ^ 2 * P ≤ 2 / r ^ 2 * (L * N) at hML
  change 4 / r * Q ≤ δ * Q at hHigh
  have hFinal := add_le_add hSpectral hSum
  change (E * N + δ * Q) + (b * N - 2 / r ^ 2 * P - 4 / r * Q) ≤ _ at hFinal
  calc
    _ = E * N + b * N - (2 / r ^ 2) * (L * N) := by dsimp only [b]; ring
    _ ≤ E * N + b * N - (2 / r ^ 2) * P := sub_le_sub_left hML _
    _ ≤ (E * N + δ * Q) + (b * N - 2 / r ^ 2 * P - 4 / r * Q) := by linarith only [hHigh]
    _ ≤ _ := hFinal

/-- Applying the exterior form reduction to the actual antisymmetric
spectator slices of the neutral state. The ionic reference energy is the
energy of the supplied ion, and the low-block data are required for this
same spectator sector. -/
theorem actualTaggedExteriorIonicForm {mol : Molecule} (hCharge : totalCharge mol = 3)
    {D C δ : ℝ} (hD : 0 < D) (hNuc : ∀ a, ‖mol.position a‖ ≤ D)
    (e : Division 3 1 2) (neutral : State mol 3) (ion : State mol 2)
    (hLowHigh : ∀ s : State mol 2, ∃ lo hi : Spins 2 → Config 2 → ℂ,
      (∀ σ, ∀ᵐ y, s.ψ σ y = lo σ y + hi σ y) ∧
      (∀ σ, MemLp (hi σ) 2 volume) ∧
      (∀ σ, Integrable (fun y => (∑ j : Fin 2, ‖pos y j‖) * ‖lo σ y‖ ^ 2) volume) ∧
      (∑ σ, ∫ y, (∑ j : Fin 2, ‖pos y j‖) * ‖lo σ y‖ ^ 2) ≤ C * D * s.normSq ∧
      ion.energy * s.normSq + δ * (∑ σ, ∫ y, ‖hi σ y‖ ^ 2) ≤ s.energy) :
    ∀ᵐ X : Config 1, 2 * D ≤ ‖pos X 0‖ → 4 / ‖pos X 0‖ ≤ δ →
      ∀ τ : Spins 1,
      let r := ‖pos X 0‖
      let U := fun σ y => neutral.ψ (e.joinSpin (τ, σ)) (e.join X y)
      let G := fun σ p y => neutral.grad (e.joinSpin (τ, σ)) (e (.inr p.1), p.2) (e.join X y)
      let N := ∑ σ, ∫ y, ‖U σ y‖ ^ 2
      (ion.energy - neutral.energy - 1 / r - ((6 + 2 * C) * D) / r ^ 2) * N ≤
        ((∑ σ, energyForm mol (U σ) (G σ)) +
          ∑ σ, ∫ y, mol.tagEnergy X y * ‖U σ y‖ ^ 2) - neutral.energy * N := by
  filter_upwards [neutral.exists_slice e] with X hX
  intro hR hGap τ
  obtain ⟨s, hWave, hGrad⟩ := hX τ
  obtain ⟨lo, hi, hSp, hHi, hInt, hMom, hSpec⟩ := hLowHigh s
  let r := ‖pos X 0‖
  let B := ∑ a, mol.charge a * ‖mol.position a‖
  have hr : 0 < r := by change 0 < ‖pos X 0‖; linarith
  have hn (a : Fin mol.numNuclei) : ‖mol.position a‖ ≤ r / 2 := by
    have h := hNuc a
    change ‖mol.position a‖ ≤ ‖pos X 0‖ / 2
    linarith only [h, hR]
  have hB : B ≤ 3 * D := by
    exact (Finset.sum_le_sum (fun a _ =>
      mul_le_mul_of_nonneg_left (hNuc a) (mol.charge_pos a).le)).trans_eq
        (by rw [← Finset.sum_mul, show (∑ a, mol.charge a) = 3 from hCharge])
  have hFloor := exterior_ionicForm_of_lowHigh hCharge X hr hn
    s.ψ lo hi s.grad s.hasH1Gradient hSp hHi hInt hMom hGap (by rw [← s.energy_eq]; exact hSpec)
  change (ion.energy - 1 / r - (2 * B + 2 * (C * D)) / r ^ 2) * s.normSq ≤
    (∑ σ, energyForm mol (s.ψ σ) (s.grad σ)) +
      ∑ σ, ∫ y, mol.tagEnergy X y * ‖s.ψ σ y‖ ^ 2 at hFloor
  have hConst : 2 * B + 2 * (C * D) ≤ (6 + 2 * C) * D := by nlinarith only [hB]
  have hTrad := div_le_div_of_nonneg_right hConst (sq_nonneg r)
  have hN0 : 0 ≤ s.normSq := by
    change 0 ≤ ∑ σ, ∫ y, ‖s.ψ σ y‖ ^ 2
    positivity
  have hFinal := sub_le_sub_right
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left hTrad (ion.energy - 1 / r)) hN0).trans hFloor)
      (neutral.energy * s.normSq)
  have hL : (ion.energy - 1 / r - (6 + 2 * C) * D / r ^ 2) * s.normSq -
      neutral.energy * s.normSq =
      (ion.energy - neutral.energy - 1 / r - (6 + 2 * C) * D / r ^ 2) * s.normSq := by ring
  rw [hL] at hFinal
  have hWave' : s.ψ = fun σ y => neutral.ψ (e.joinSpin (τ, σ)) (e.join X y) :=
    funext fun σ => funext (hWave σ)
  have hGrad' : s.grad = fun σ p y =>
      neutral.grad (e.joinSpin (τ, σ)) (e (.inr p.1), p.2) (e.join X y) :=
    funext fun σ => funext fun p => funext (hGrad σ p)
  unfold State.normSq at hFinal
  rw [hWave', hGrad'] at hFinal
  exact hFinal

end MolecularGround.Fractional.ReciprocalCrossing
