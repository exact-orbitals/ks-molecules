module

public import MolecularGround.Analysis.ConeWeight

/-!
# The pointwise estimate for the weight of a touching ball

For `F = coneWeight c R s` the function `F''[∇F, ∇F] - ¼ Δ²F` minus the force of the nuclei is
bounded below everywhere (`exists_cone_bound`). Far away in directions that are not close to `±c`,
and where the electrons with `cⱼ ≠ 0` are far away, it is at least a positive multiple of `1 / N`,
up to errors that are small for small `γ` and large `R` (`exists_cone_bound_away`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {T : ℝ}

/-- The sum of `|xⱼ - R_a|⁻²` over all electrons and nuclei. -/
def nuclearSum (mol : Molecule) (x : Config n) : ℝ :=
  ∑ j, ∑ a, ‖pos x j - mol.position a‖⁻¹ ^ 2

/-- The inverse of the smooth norm at the scale `R`. -/
def invNorm (R : ℝ) (x : Config n) : ℝ := R⁻¹ * (softNorm (R⁻¹ • x))⁻¹

/-- `x` is not close to `±c`, and the electrons with `cⱼ ≠ 0` are not close to the origin. -/
def IsAway (c : Config n) (κ : ℝ) (x : Config n) : Prop :=
  ⟪c, x⟫_ℝ ^ 2 ≤ (‖c‖ ^ 2 - κ) * ‖x‖ ^ 2 ∧ ∀ j, pos c j ≠ 0 → κ * ‖x‖ ≤ ‖pos x j‖

lemma nuclearSum_nonneg (mol : Molecule) (x : Config n) : 0 ≤ nuclearSum mol x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma le_nuclearSum (mol : Molecule) (x : Config n) (j : Fin n) (a : Fin mol.numNuclei) :
    ‖pos x j - mol.position a‖⁻¹ ^ 2 ≤ nuclearSum mol x :=
  (Finset.single_le_sum (f := fun a => ‖pos x j - mol.position a‖⁻¹ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ a)).trans (Finset.single_le_sum
      (f := fun j => ∑ a, ‖pos x j - mol.position a‖⁻¹ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j))

lemma invNorm_pos {R : ℝ} (hR : 0 < R) (x : Config n) : 0 < invNorm R x :=
  mul_pos (inv_pos.2 hR) (inv_pos.2 (softNorm_pos _))

lemma invNorm_le_one {R : ℝ} (hR : 1 ≤ R) (x : Config n) : invNorm R x ≤ 1 :=
  (mul_le_of_le_one_left (inv_pos.2 (softNorm_pos _)).le (inv_le_one_of_one_le₀ hR)).trans
    (inv_le_one_of_one_le₀ (one_le_softNorm _))

lemma weightPotential_coneWeight (c : Config n) {R : ℝ} (hR : R ≠ 0) (s : SoftSlope T)
    (x : Config n) : weightPotential (coneWeight c R s) x =
      R⁻¹ * ∑ p, ∑ q, hessian s.weight p q (R⁻¹ • x) *
        ((c p + s.slope (R⁻¹ • x) * softUnit p (R⁻¹ • x)) *
          (c q + s.slope (R⁻¹ • x) * softUnit q (R⁻¹ • x))) -
        1 / 4 * (R⁻¹ ^ 3 * Δ (Δ s.weight) (R⁻¹ • x)) := by
  rw [weightPotential, bilaplacian_coneWeight c s hR, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hessian_coneWeight c s hR, partialDeriv_coneWeight c s hR, partialDeriv_coneWeight c s hR]
  ring

namespace SoftSlope

variable (s : SoftSlope T)

lemma slope_bounds (x : Config n) : 0 ≤ s.slope x ∧ s.slope x ≤ T + 1 :=
  ⟨s.τ_nonneg.trans (s.slope_mem x).1, (s.slope_mem x).2.trans (add_le_add s.τ_le s.γ_le)⟩

lemma sum_gradient_sq_le (c y : Config n) :
    ∑ p, (c p + s.slope y * softUnit p y) ^ 2 ≤ 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 := by
  have h1 : ∀ p, (c p + s.slope y * softUnit p y) ^ 2 ≤
      2 * c p ^ 2 + 2 * (T + 1) ^ 2 * softUnit p y ^ 2 := by
    intro p
    have h2 : s.slope y ^ 2 ≤ (T + 1) ^ 2 :=
      pow_le_pow_left₀ (s.slope_bounds y).1 (s.slope_bounds y).2 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (softUnit p y))
    nlinarith [sq_nonneg (c p - s.slope y * softUnit p y)]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) (sum_softUnit_sq_le y)) _

end SoftSlope

/-- The gradient of the weight in the position of one electron is bounded. -/
lemma norm_pos_gradient_coneWeight_le (c : Config n) {R : ℝ} (hR : R ≠ 0) (s : SoftSlope T)
    (x : Config n) (j : Fin n) :
    ‖pos (∇ (coneWeight c R s) x) j‖ ≤ 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 + 1 := by
  have h1 := s.sum_gradient_sq_le c (R⁻¹ • x)
  set G := 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  refine (norm_pos_le _ j).trans (abs_le_of_sq_le_sq' ?_ (by positivity) |>.2)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [gradient_apply, partialDeriv_coneWeight c s hR]
  nlinarith

/-- If `cⱼ = 0`, then the gradient of the weight is small near the nuclei. -/
lemma norm_pos_gradient_coneWeight_le_sq (c : Config n) {R : ℝ} (hR : 0 < R) (s : SoftSlope T)
    (x : Config n) (j : Fin n) (hc : pos c j = 0) :
    ‖pos (∇ (coneWeight c R s) x) j‖ ≤ (T + 1) * R⁻¹ * invNorm R x * ‖pos x j‖ ^ 2 := by
  set y := R⁻¹ • x with hy
  have h1 : ‖pos y j‖ = R⁻¹ * ‖pos x j‖ := by
    have h2 : pos y j = R⁻¹ • pos x j := rfl
    rw [h2, norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le]
  obtain ⟨i1, i2⟩ := inv_mem j y
  have h2 : (1 - powerAt j (-1 / 2) y) * ‖pos y j‖ ≤ ‖pos y j‖ ^ 2 := by
    rw [pow_two]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h3 := powerAt_half_mul j y
    have h4 : powerAt j (1 / 2) y ≤ 1 + ‖pos y j‖ := by
      rw [powerAt, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg (pos y j)]
    have h5 : 1 ≤ powerAt j (1 / 2) y := by nlinarith
    nlinarith
  obtain ⟨e1, e2⟩ := s.slope_bounds y
  have hN := (inv_pos.2 (softNorm_pos y)).le
  rw [pos_gradient_coneWeight c hR.ne', hc, zero_add, ← hy, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg e1 hN) (sub_nonneg.2 i2)), mul_assoc]
  calc _ ≤ s.slope y * (softNorm y)⁻¹ * ‖pos y j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg e1 hN)
    _ ≤ (T + 1) * (softNorm y)⁻¹ * ‖pos y j‖ ^ 2 := by gcongr
    _ = _ := by rw [h1, invNorm]; ring

/-- One term of the force of the nuclei. -/
lemma force_le (d v : R3) : (‖d‖ ^ 3)⁻¹ * ⟪d, v⟫_ℝ ≤ ‖d‖⁻¹ ^ 2 * ‖v‖ := by
  rcases eq_or_ne ‖d‖ 0 with h0 | h0
  · simp [h0]
  · calc _ ≤ (‖d‖ ^ 3)⁻¹ * (‖d‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
      _ = _ := by field_simp

lemma inv_sq_mul_le (y a : R3) {A : ℝ} (ha : ‖a‖ ≤ A) :
    ‖y - a‖⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ 2 + 2 * A ^ 2 * ‖y - a‖⁻¹ ^ 2 := by
  have h1 : ‖y‖ ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 * A ^ 2 := by
    have h2 : ‖y‖ ≤ ‖y - a‖ + A := (norm_le_norm_sub_add y a).trans (by linarith)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖y - a‖ - A)]
  have h2 : ‖y - a‖⁻¹ ^ 2 * ‖y - a‖ ^ 2 ≤ 1 := by
    rw [← mul_pow]
    rcases eq_or_ne ‖y - a‖ 0 with h0 | h0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_pow]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖y - a‖⁻¹)
  linarith

/-- **A lower bound everywhere.** -/
lemma exists_cone_bound (mol : Molecule) (c : Config n) (T : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ R, 1 ≤ R → ∀ (s : SoftSlope T) (x : Config n), -(C * (1 + nuclearSum mol x)) ≤
      weightPotential (coneWeight c R s) x - nuclearForce mol (coneWeight c R s) x := by
  obtain ⟨B, hB, hb⟩ := SoftSlope.exists_bilaplacian_le n T
  set G := 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set Z := ∑ a, mol.charge a with hZ
  have hZ1 : ∀ a, mol.charge a ≤ Z := fun a =>
    Finset.single_le_sum (fun a _ => (mol.charge_pos a).le) (Finset.mem_univ a)
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  refine ⟨2 * G + B + Z * (G + 1), by positivity, fun R hR s x => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  set y := R⁻¹ • x with hy
  have hN := inv_pos.2 (softNorm_pos y)
  have hN1 := inv_le_one_of_one_le₀ (one_le_softNorm y)
  have hS := nuclearSum_nonneg mol x
  have h1 := s.neg_le_sum_hessian y fun p => c p + s.slope y * softUnit p y
  have h2 := s.sum_gradient_sq_le c y
  have h3 : 2 * s.γ * (softNorm y)⁻¹ * ∑ p, (c p + s.slope y * softUnit p y) ^ 2 ≤ 2 * G := by
    have h4 : 2 * s.γ * (softNorm y)⁻¹ ≤ 2 := by
      have := (mul_le_of_le_one_left hN.le s.γ_le).trans hN1
      linarith
    exact mul_le_mul h4 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two
  have h4 : R⁻¹ ^ 3 * Δ (Δ s.weight) y ≤ B := by
    have h5 : Δ (Δ s.weight) y ≤ B :=
      ((le_abs_self _).trans (hb s y)).trans (mul_le_of_le_one_right hB hN1)
    calc _ ≤ R⁻¹ ^ 3 * B := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := mul_le_of_le_one_left hB (pow_le_one₀ hRi0.le hRi)
  have h5 : -(2 * G) ≤ R⁻¹ * ∑ p, ∑ q, hessian s.weight p q y *
      ((c p + s.slope y * softUnit p y) * (c q + s.slope y * softUnit q y)) := by
    have h6 := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg h3) h1) hRi0.le
    refine le_trans ?_ h6
    nlinarith
  have h6 : nuclearForce mol (coneWeight c R s) x ≤ Z * (G + 1) * nuclearSum mol x := by
    rw [nuclearForce, nuclearSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    calc _ ≤ mol.charge a * (‖pos x j - mol.position a‖⁻¹ ^ 2 * (G + 1)) := by
          refine mul_le_mul_of_nonneg_left ((force_le _ _).trans ?_) (mol.charge_pos a).le
          exact mul_le_mul_of_nonneg_left (norm_pos_gradient_coneWeight_le c hR0.ne' s x j)
            (sq_nonneg _)
      _ ≤ Z * (‖pos x j - mol.position a‖⁻¹ ^ 2 * (G + 1)) :=
          mul_le_mul_of_nonneg_right (hZ1 a) (by positivity)
      _ = _ := by ring
  rw [weightPotential_coneWeight c hR0.ne', ← hy]
  have h7 : 0 ≤ (2 * G + B) * nuclearSum mol x := by positivity
  have h8 : 0 ≤ Z * (G + 1) := by positivity
  linarith

/-- Far away the term `F''[∇F, ∇F]` is at least a multiple of `1 / N`. -/
lemma exists_weightPotential_away (c : Config n) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∃ Y, 0 ≤ Y ∧ ∀ R, 1 ≤ R → ∀ s : SoftSlope ρ, ρ / 2 ≤ s.τ → ∀ x : Config n,
      R * Y ≤ ‖x‖ → IsAway c κ x →
      (3 * ρ * κ / 32 - C * s.γ - C * R⁻¹) * invNorm R x ≤
        weightPotential (coneWeight c R s) x := by
  obtain ⟨B, hB, hb⟩ := SoftSlope.exists_bilaplacian_le n ρ
  obtain ⟨Y, hY, hquad⟩ := exists_le_softQuad c hκ
  set G := 2 * ‖c‖ ^ 2 + 2 * (ρ + 1) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set Y₁ := n + 1 + 32 * (ρ + 1) ^ 3 * (1 + n) / (ρ * κ) with hY₁
  have hY₁0 : 0 ≤ Y₁ := by positivity
  refine ⟨2 * G + B, by positivity, Y + Y₁, by positivity, fun R hR s hτ x hX hx => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  set y := R⁻¹ • x with hy
  have hxy : ‖y‖ = R⁻¹ * ‖x‖ := by rw [hy, norm_smul, Real.norm_of_nonneg hRi0.le]
  have hyY : Y + Y₁ ≤ ‖y‖ := by
    calc Y + Y₁ = R⁻¹ * (R * (Y + Y₁)) := by field_simp
      _ ≤ _ := by rw [hxy]; gcongr
  have hN0 := softNorm_pos y
  have hN := inv_pos.2 hN0
  have hV : invNorm R x = R⁻¹ * (softNorm y)⁻¹ := rfl
  have hV0 := invNorm_pos hR0 x
  obtain ⟨e1, e2⟩ := s.slope_bounds y
  have e3 : ρ / 2 ≤ s.slope y := hτ.trans (s.slope_mem y).1
  have h1 : κ / 2 ≤ softQuad y fun p => c p := by
    refine hquad y (by linarith) ?_ fun j hj => ?_
    · have h2 : ⟪c, y⟫_ℝ = R⁻¹ * ⟪c, x⟫_ℝ := real_inner_smul_right _ _ _
      rw [h2, hxy, mul_pow, mul_pow]
      calc _ ≤ R⁻¹ ^ 2 * ((‖c‖ ^ 2 - κ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hx.1 (sq_nonneg _)
        _ = _ := by ring
    · have h2 : pos y j = R⁻¹ • pos x j := rfl
      rw [h2, hxy, norm_smul, Real.norm_of_nonneg hRi0.le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hx.2 j hj) hRi0.le
  have h2 : (ρ + 1) ^ 3 * softQuad y (fun p => softUnit p y) ≤ ρ * κ / 32 := by
    have h3 := softQuad_softUnit_le y
    have h4 : 1 + 32 * (ρ + 1) ^ 3 * (1 + n) / (ρ * κ) ≤ softNorm y := by
      have := norm_le_softNorm y
      linarith
    have h5 : 0 ≤ 32 * (ρ + 1) ^ 3 * (1 + n) / (ρ * κ) := by positivity
    have h6 : 32 * (ρ + 1) ^ 3 * (1 + n) / (ρ * κ) ≤ softNorm y ^ 2 := by nlinarith
    have h7 : (ρ + 1) ^ 3 * (1 + n) ≤ ρ * κ / 32 * softNorm y ^ 2 := by
      calc _ = ρ * κ / 32 * (32 * (ρ + 1) ^ 3 * (1 + n) / (ρ * κ)) := by field_simp
        _ ≤ _ := by gcongr
    have h8 : softNorm y ^ 2 * ((ρ + 1) ^ 3 * softQuad y (fun p => softUnit p y)) ≤
        softNorm y ^ 2 * (ρ * κ / 32) := by
      calc _ = (ρ + 1) ^ 3 * (softNorm y ^ 2 * softQuad y (fun p => softUnit p y)) := by ring
        _ ≤ (ρ + 1) ^ 3 * (1 + n) := by gcongr
        _ ≤ _ := by rw [mul_comm (softNorm y ^ 2)]; exact h7
    exact le_of_mul_le_mul_left h8 (pow_pos hN0 2)
  have h3 : ρ * κ / 8 - ρ * κ / 32 - 2 * G * s.γ ≤
      s.slope y * softQuad y (fun p => c p + s.slope y * softUnit p y) -
        2 * s.γ * ∑ p, (c p + s.slope y * softUnit p y) ^ 2 := by
    have h4 := le_softQuad_add y (fun p => c p) fun p => s.slope y * softUnit p y
    rw [softQuad_const_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 e1
    have h6 : s.slope y * (s.slope y ^ 2 * softQuad y (fun p => softUnit p y)) ≤ ρ * κ / 32 := by
      refine le_trans ?_ h2
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e1 e2 3) (softQuad_nonneg y _)
    have h7 : ρ / 2 * (1 / 2 * (κ / 2)) ≤ s.slope y * (1 / 2 * softQuad y fun p => c p) :=
      mul_le_mul e3 (by linarith) (by positivity) e1
    have h8 := mul_le_mul_of_nonneg_left (s.sum_gradient_sq_le c y)
      (mul_nonneg zero_le_two s.γ_nonneg)
    rw [← hG] at h8
    linarith
  have h4 : (ρ * κ / 8 - ρ * κ / 32 - 2 * G * s.γ) * invNorm R x ≤
      R⁻¹ * ∑ p, ∑ q, hessian s.weight p q y *
        ((c p + s.slope y * softUnit p y) * (c q + s.slope y * softUnit q y)) := by
    have h5 := (mul_le_mul_of_nonneg_left h3 hN.le).trans
      (s.le_sum_hessian y fun p => c p + s.slope y * softUnit p y)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 hRi0.le)
    rw [hV]
    ring
  have h5 : R⁻¹ ^ 3 * Δ (Δ s.weight) y ≤ B * R⁻¹ * invNorm R x := by
    calc _ ≤ R⁻¹ ^ 3 * (B * (softNorm y)⁻¹) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb s y)) (by positivity)
      _ = R⁻¹ * (R⁻¹ * (R⁻¹ * (B * (softNorm y)⁻¹))) := by ring
      _ ≤ 1 * (R⁻¹ * (R⁻¹ * (B * (softNorm y)⁻¹))) :=
          mul_le_mul_of_nonneg_right hRi (by positivity)
      _ = _ := by rw [hV]; ring
  have h6 : 0 ≤ (B * s.γ + 2 * G * R⁻¹) * invNorm R x := by
    have := s.γ_nonneg
    positivity
  have h7 : 0 ≤ B * R⁻¹ * invNorm R x := by positivity
  rw [weightPotential_coneWeight c hR0.ne', ← hy]
  linarith

/-- The force of a nucleus on an electron that is far away, or whose gradient of the weight is
small near the nuclei. -/
lemma force_le_away (mol : Molecule) (c : Config n) {κ A G R : ℝ} (hκ : 0 < κ)
    (hG : 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 = G) (hR : 1 ≤ R) (s : SoftSlope T) {x : Config n}
    (hxR : R ≤ ‖x‖) (hxA : 2 * A / κ ≤ ‖x‖) (hx : IsAway c κ x) (j : Fin n)
    (a : Fin mol.numNuclei) (hAa : ‖mol.position a‖ ≤ A) :
    (‖pos x j - mol.position a‖ ^ 3)⁻¹ *
      ⟪pos x j - mol.position a, pos (∇ (coneWeight c R s) x) j⟫_ℝ ≤
      8 * (G + 1) / κ ^ 2 * ‖x‖⁻¹ * invNorm R x +
        (T + 1) * (2 + 2 * A ^ 2) * R⁻¹ * (1 + nuclearSum mol x) * invNorm R x := by
  have hG0 : 0 ≤ G := by rw [← hG]; positivity
  have hR0 : 0 < R := by linarith
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  have hx0 : 0 < ‖x‖ := by linarith
  have hT : 0 ≤ T + 1 := (s.slope_bounds x).1.trans (s.slope_bounds x).2
  have hV0 := invNorm_pos hR0 x
  have hS := nuclearSum_nonneg mol x
  refine (force_le _ _).trans ?_
  set d := ‖pos x j - mol.position a‖⁻¹ with hd
  have hd0 : 0 ≤ d := inv_nonneg.2 (norm_nonneg _)
  by_cases hc : pos c j = 0
  · have h7 := mul_le_mul_of_nonneg_left (norm_pos_gradient_coneWeight_le_sq c hR0 s x j hc)
      (sq_nonneg d)
    have h8 := inv_sq_mul_le (pos x j) (mol.position a) hAa
    have h9 := le_nuclearSum mol x j a
    rw [← hd] at h8 h9
    have h10 : d ^ 2 * ‖pos x j‖ ^ 2 ≤ (2 + 2 * A ^ 2) * (1 + nuclearSum mol x) := by
      have h11 := mul_le_mul_of_nonneg_left h9 (sq_nonneg A)
      nlinarith
    have h11 : 0 ≤ 8 * (G + 1) / κ ^ 2 * ‖x‖⁻¹ * invNorm R x := by positivity
    have h12 : 0 ≤ (T + 1) * R⁻¹ * invNorm R x := by positivity
    calc _ ≤ (T + 1) * R⁻¹ * invNorm R x * (d ^ 2 * ‖pos x j‖ ^ 2) := h7.trans_eq (by ring)
      _ ≤ (T + 1) * R⁻¹ * invNorm R x * ((2 + 2 * A ^ 2) * (1 + nuclearSum mol x)) :=
          mul_le_mul_of_nonneg_left h10 h12
      _ = (T + 1) * (2 + 2 * A ^ 2) * R⁻¹ * (1 + nuclearSum mol x) * invNorm R x := by ring
      _ ≤ _ := le_add_of_nonneg_left h11
  · have h7 := hx.2 j hc
    have h8 : A ≤ κ * ‖x‖ / 2 := by
      rw [div_le_iff₀ hκ] at hxA
      linarith
    have h9 : κ * ‖x‖ / 2 ≤ ‖pos x j - mol.position a‖ := by
      have := norm_sub_norm_le (pos x j) (mol.position a)
      linarith
    have h10 : d ≤ (κ * ‖x‖ / 2)⁻¹ := inv_anti₀ (by positivity) h9
    have h11 : ‖x‖⁻¹ ≤ 2 * invNorm R x := by
      have h12 : R * softNorm (R⁻¹ • x) ≤ 2 * ‖x‖ := by
        have h13 := mul_le_mul_of_nonneg_left (softNorm_le (R⁻¹ • x)) hR0.le
        rw [norm_smul, Real.norm_of_nonneg hRi0.le, mul_add, mul_inv_cancel_left₀ hR0.ne'] at h13
        linarith
      have h14 := mul_pos hR0 (softNorm_pos (R⁻¹ • x))
      rw [invNorm, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ h14, inv_mul_le_iff₀ hx0]
      linarith
    have h12 := norm_pos_gradient_coneWeight_le c hR0.ne' s x j
    rw [hG] at h12
    have h13 : 0 ≤ (T + 1) * (2 + 2 * A ^ 2) * R⁻¹ * (1 + nuclearSum mol x) * invNorm R x := by
      positivity
    calc d ^ 2 * ‖pos (∇ (coneWeight c R s) x) j‖ ≤ (κ * ‖x‖ / 2)⁻¹ ^ 2 * (G + 1) := by gcongr
      _ = 4 * (G + 1) / κ ^ 2 * ‖x‖⁻¹ * ‖x‖⁻¹ := by field_simp; ring
      _ ≤ 4 * (G + 1) / κ ^ 2 * ‖x‖⁻¹ * (2 * invNorm R x) := by gcongr
      _ = 8 * (G + 1) / κ ^ 2 * ‖x‖⁻¹ * invNorm R x := by ring
      _ ≤ _ := le_add_of_nonneg_right h13

/-- Far away the force of the nuclei is small compared to `1 / N`. -/
lemma exists_nuclearForce_away (mol : Molecule) (c : Config n) {T κ ε : ℝ} (hκ : 0 < κ)
    (hT : 0 ≤ T) (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∃ X, 0 ≤ X ∧ ∀ R, 1 ≤ R → ∀ (s : SoftSlope T)
      (x : Config n), R + X ≤ ‖x‖ → IsAway c κ x → nuclearForce mol (coneWeight c R s) x ≤
        (ε + C * R⁻¹ * (1 + nuclearSum mol x)) * invNorm R x := by
  set G := 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set Z := ∑ _j : Fin n, ∑ a, mol.charge a with hZ
  have hZ0 : 0 ≤ Z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  set A := ∑ a, ‖mol.position a‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hAa : ∀ a, ‖mol.position a‖ ≤ A := fun a =>
    Finset.single_le_sum (f := fun a => ‖mol.position a‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  have hX1 : 0 ≤ 2 * A / κ := by positivity
  have hX2 : 0 ≤ Z * (8 * (G + 1) / κ ^ 2) / ε := by positivity
  refine ⟨Z * ((T + 1) * (2 + 2 * A ^ 2)), by positivity, 2 * A / κ +
    Z * (8 * (G + 1) / κ ^ 2) / ε, by positivity, fun R hR s x hX hx => ?_⟩
  have hx0 : 0 < ‖x‖ := by linarith
  have hV0 := invNorm_pos (by linarith : 0 < R) x
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (force_le_away mol c hκ hG.symm hR s (by linarith) (by linarith) hx j a (hAa a))
      (mol.charge_pos a).le).trans ?_
  simp only [← Finset.sum_mul]
  rw [← hZ, ← add_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hV0.le
  have h8 : Z * (8 * (G + 1) / κ ^ 2) * ‖x‖⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx0, ← div_le_iff₀' hε]
    linarith
  linarith

/-- **The lower bound far away.** -/
lemma exists_cone_bound_away (mol : Molecule) (c : Config n) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ R, 1 ≤ R → ∃ X, ∀ s : SoftSlope ρ, ρ / 2 ≤ s.τ → ∀ x : Config n,
      X ≤ ‖x‖ → IsAway c κ x →
      (ρ * κ / 16 - C * s.γ - C * R⁻¹ * (1 + nuclearSum mol x)) * invNorm R x ≤
        weightPotential (coneWeight c R s) x - nuclearForce mol (coneWeight c R s) x := by
  obtain ⟨C₁, hC₁, Y, hY, h1⟩ := exists_weightPotential_away c hρ hκ
  obtain ⟨C₂, hC₂, X, hX, h2⟩ := exists_nuclearForce_away mol c hκ hρ.le
    (ε := ρ * κ / 32) (by positivity)
  refine ⟨C₁ + C₂, by positivity, fun R hR => ⟨R * Y + (R + X), fun s hτ x hx ha => ?_⟩⟩
  have hR0 : 0 < R := by linarith
  have h3 := h1 R hR s hτ x (by linarith) ha
  have h4 := h2 R hR s x (by linarith [mul_nonneg hR0.le hY]) ha
  have h5 : 0 ≤ (C₂ * s.γ + C₁ * R⁻¹ * nuclearSum mol x) * invNorm R x := by
    have := s.γ_nonneg
    have := nuclearSum_nonneg mol x
    have := invNorm_pos hR0 x
    positivity
  linarith

end MolecularGround
