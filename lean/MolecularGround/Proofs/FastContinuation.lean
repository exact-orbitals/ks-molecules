module

public import MolecularGround.Analysis.GoodFrames
public import MolecularGround.Analysis.ShellSum
public import MolecularGround.Analysis.SlopeProfile
public import MolecularGround.Analysis.SlopeRadius
public import MolecularGround.Proofs.CurveContinuation
public import MolecularGround.Proofs.CurveEnergy
public import MolecularGround.Proofs.ShellBound

/-!
# The continuation in the common scale of all electrons but one

`FastContinuation` follows from the continuation along the curves `s - i t σ(s)`
(`curveContinuation`), the energy estimate on them (`curveEnergyBound`) and the bound on shells at
real positions (`shellBound`). For every direction of the fast electrons there are coordinates in
which none of their components is small. So finitely many rotations, one curve for every size of the
configuration, and complex conjugation for the negative slopes give pieces that cover the region.
-/

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {mol : Molecule} {D E : ℝ}

/-- The slopes up to `N` that are nonnegative (for `s = true`) or negative (for `s = false`). -/
def slopeSet (s : Bool) (N : ℝ) : Set ℝ := {t | (s = true ↔ 0 ≤ t) ∧ |t| ≤ N}

/-- `V` has the bound on shells that follows from the energy estimate, where `Q` is the constant of
the estimate and `Y` is the size of the curve. -/
def HasShellBound (D : ℝ) (j : Fin n) (Ψ : Config n → ℂ) (A : Set (Config n)) (S : Set ℝ)
    (Q Y : ℝ) (V : ℂ → Config n → ℂ) : Prop :=
  ∀ t ∈ S, ∀ δ M ρ : ℝ, 0 < δ → 8 * δ < D →
    ∫ x, ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ ^ 2 ≤ M → 1 ≤ ρ →
    ∫⁻ x in A ∩ fastShell j ρ,
      ‖Real.exp (D * ‖others j x‖) • V (1 - t * Complex.I) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.exp (6 * ρ * (δ + Q * |t| / Y) + Q + 2 * D) * M)

lemma HasShellBound.mono {Ψ : Config n → ℂ} {A : Set (Config n)} {S : Set ℝ} {Q Q' Y : ℝ}
    {V : ℂ → Config n → ℂ} (h : HasShellBound D j Ψ A S Q Y V) (hY : 0 ≤ Y) (hQ : Q ≤ Q') :
    HasShellBound D j Ψ A S Q' Y V := fun t ht δ M ρ hδ hδD hM hρ => by
  have hM0 : 0 ≤ M := (integral_nonneg fun x => sq_nonneg _).trans hM
  refine (h t ht δ M ρ hδ hδD hM hρ).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-- **The piece of one rotation and one curve, for nonnegative slopes.** -/
lemma exists_curvePiece (hcont : CurveContinuation) (henergy : CurveEnergyBound) (mol : Molecule)
    (hD : 0 < D) (hE : E = -(1 / 2) * D ^ 2) (T : R3 ≃ₗᵢ[ℝ] R3) (L : ℝ) (j : Fin n) :
    ∃ P ≥ 1, ∀ Ψ : Config n → ℂ, IsLocalizedSolution mol E Ψ →
      (∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume) →
      ∀ Y N : ℝ, 0 ≤ N → P * (1 + N) ^ P ≤ Y → (∀ b, ‖mol.position b‖ ≤ Y) →
        ∃ O V, IsFastPiece D j Ψ (fastEnergy mol j) (curveSet j T L Y) O (Icc 0 N) V ∧
          HasShellBound D j Ψ (curveSet j T L Y) (Icc 0 N) (P * (1 + N) ^ P) Y V := by
  obtain ⟨K, hK, hslope⟩ := exists_isSlope L
  obtain ⟨P, hP, hP'⟩ := henergy (mol.turn T) n E D K hD hK
  refine ⟨P, hP, fun Ψ hΨ hdecay Y N hN hY hb => ?_⟩
  have hQ : 0 < P * (1 + N) ^ P := by positivity
  have hY0 : 0 < Y := hQ.trans_le hY
  obtain ⟨σ, hσ, hσL⟩ := hslope Y hY0
  have hdecay' : ∀ r < D,
      MemLp (fun x => Real.exp (r * ‖x‖) • Ψ ((turn T).symm x)) 2 volume := fun r hr => by
    simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using
      (hdecay r hr).comp_measurePreserving (turn (k := n) T).symm.measurePreserving
  obtain ⟨U, G, ρ₀, hρ₀, hU⟩ := hcont (mol.turn T) n E D _ (hΨ.turn T) hD hdecay' K Y σ hσ
    (fun b k => (PiLp.norm_apply_le (T (mol.position b)) k).trans
      ((T.norm_map _).trans_le (hb b))) N hN
  refine ⟨_, _, isFastPiece_of_curve hN hρ₀ hE hσ (fun s h1 h2 => (hσL s h1 h2).1) hU,
    fun t ht δ M ρ hδ hδD hM hρ => ?_⟩
  have h1 : 1 - (t : ℂ) * Complex.I - 1 = -(t * Complex.I) := by ring
  simp only [h1, abs_of_nonneg ht.1]
  exact lintegral_curveSet_le hD hσ (fun s h1 h2 => (hσL s h1 h2).2) hU.family hδ hδD
    (div_nonneg (mul_nonneg hQ.le ht.1) hY0.le) ht
    (hP' N hN Y hY σ hσ _ _ _ hU.family δ hδ hδD t ht) (hdecay _ (by linarith)) hM hρ

/-- **The piece of one rotation and one curve, for one sign of the slopes.** -/
lemma exists_signedPiece (hcont : CurveContinuation) (henergy : CurveEnergyBound) (mol : Molecule)
    (hD : 0 < D) (hE : E = -(1 / 2) * D ^ 2) (T : R3 ≃ₗᵢ[ℝ] R3) (L : ℝ) (j : Fin n) :
    ∃ P ≥ 1, ∀ Ψ : Config n → ℂ, IsLocalizedSolution mol E Ψ →
      (∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume) →
      ∀ Y N : ℝ, 0 ≤ N → P * (1 + N) ^ P ≤ Y → (∀ b, ‖mol.position b‖ ≤ Y) → ∀ s : Bool,
        ∃ O V, IsFastPiece D j Ψ (fastEnergy mol j) (curveSet j T L Y) O (slopeSet s N) V ∧
          HasShellBound D j Ψ (curveSet j T L Y) (slopeSet s N) (P * (1 + N) ^ P) Y V := by
  obtain ⟨P, hP, h⟩ := exists_curvePiece hcont henergy mol hD hE T L j
  refine ⟨P, hP, fun Ψ hΨ hdecay Y N hN hY hb s => ?_⟩
  cases s
  · have hS : ∀ t ∈ slopeSet false N, t < 0 ∧ -t ∈ Icc 0 N := fun t ht => by
      have h1 : t < 0 := not_le.1 fun h => absurd (ht.1.2 h) (by simp)
      exact ⟨h1, by linarith, (neg_le_abs t).trans ht.2⟩
    have hconj : ∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • conj (Ψ x)) 2 volume :=
      fun r hr => by
        simpa only [Pi.star_def, RCLike.star_def, Complex.real_smul, map_mul,
          Complex.conj_ofReal] using (hdecay r hr).star
    obtain ⟨O, V, h1, h2⟩ := h _ hΨ.conj hconj Y N hN hY hb
    refine ⟨_, _, h1.of_conj (fun t ht => (hS t ht).2) fun t ht => ?_,
      fun t ht δ M ρ hδ hδD hM hρ => ?_⟩
    · funext x
      rw [fastEnergy, ite_eq_right (not_le.2 (hS t ht).1), fastEnergy,
        ite_eq_left (hS t ht).2.1]
      simp
    · have h3 := h2 (-t) (hS t ht).2 δ M ρ hδ hδD (by
        simpa only [norm_smul, Complex.norm_conj] using hM) hρ
      rw [abs_neg] at h3
      refine (lintegral_congr fun x => ?_).trans_le h3
      have h4 : conj (1 - (t : ℂ) * Complex.I) = 1 - ((-t : ℝ) : ℂ) * Complex.I := by simp
      have h5 : ∀ (a : ℝ) (z : ℂ), ‖a • conj z‖ₑ = ‖a • z‖ₑ := fun a z => by
        rw [← ofReal_norm, ← ofReal_norm, norm_smul, norm_smul, Complex.norm_conj]
      simp only [h4, h5]
  · have hS : ∀ t ∈ slopeSet true N, t ∈ Icc 0 N := fun t ht =>
      ⟨ht.1.1 rfl, (le_abs_self t).trans ht.2⟩
    obtain ⟨O, V, h1, h2⟩ := h Ψ hΨ hdecay Y N hN hY hb
    exact ⟨O, V, ⟨h1.isOpen, h1.family, fun t ht => h1.mem t (hS t ht),
      fun t ht => h1.solution t (hS t ht)⟩, fun t ht => h2 t (hS t ht)⟩

/-! ## The cover -/

/-- The set of a rotation from the finite family contains the configurations of a shell, if the size
`Y` of the curve is about `c'ρ / 8`. -/
lemma exists_mem_curveSet {F : Finset (R3 ≃ₗᵢ[ℝ] R3)} {c c' C t ρ Y : ℝ} (hc' : 0 < c')
    (hF : ∀ x : Config n, 0 < ‖others j x‖ → (∀ i, i ≠ j → c * ‖others j x‖ ≤ ‖pos x i‖) →
      ∃ T ∈ F, ∀ i, i ≠ j → ∀ k, c' * ‖others j x‖ < |T (pos x i) k|)
    (hC : 16 / c' ≤ C) (hρ : 0 < ρ) (hY : c' * ρ / 8 ≤ Y) (hY' : 4 * Y ≤ c' * ρ) {x : Config n}
    (hx : x ∈ fastRegion j c C t ∩ fastShell j ρ) : ∃ T ∈ F, x ∈ curveSet j T (17 / c') Y := by
  obtain ⟨⟨-, h2, -, h4⟩, h5, h6⟩ := hx
  have hr : 0 < ‖others j x‖ := hρ.trans_le h5
  obtain ⟨T, hT, hTx⟩ := hF x hr fun i hi => (h4 i hi).1.le
  have hC0 : 0 < C := (by positivity : 0 < 16 / c').trans_le hC
  have hk : ∀ i k, |T (pos x i) k| ≤ ‖pos x i‖ := fun i k =>
    (PiLp.norm_apply_le (T (pos x i)) k).trans (T.norm_map _).le
  refine ⟨T, hT, fun p => ?_⟩
  split_ifs with hp
  · refine (hk p.1 p.2).trans_lt ?_
    rw [hp]
    have h7 : 16 / c' * ‖pos x j‖ < 2 * ρ :=
      ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans_lt h2).trans_le h6
    have h8 : ‖pos x j‖ < c' * ρ / 8 := by
      have h9 := mul_lt_mul_of_pos_left h7 hc'
      have h10 : c' * (16 / c' * ‖pos x j‖) = 16 * ‖pos x j‖ := by field_simp
      linarith
    exact h8.trans_le hY
  · refine ⟨hY'.trans_lt ((mul_le_mul_of_nonneg_left h5 hc'.le).trans_lt (hTx p.1 hp p.2)),
      (hk p.1 p.2).trans_lt ?_⟩
    have h7 : ‖pos x p.1‖ ≤ ‖others j x‖ := by
      rw [← pos_others_of_ne hp]
      exact norm_pos_le _ _
    have h8 : 17 / c' * (c' * ρ / 8) ≤ 17 / c' * Y := by gcongr
    have h9 : 17 / c' * (c' * ρ / 8) = 17 * ρ / 8 := by field_simp
    linarith

/-! ## The constants -/

lemma estimate_le {P C : ℝ} (hP : 1 ≤ P) (hC : P + 1 ≤ C) (t : ℝ) :
    P * (1 + (⌈|t|⌉₊ : ℝ)) ^ P * (1 + |t|) ≤ P * 2 ^ P * (1 + |t|) ^ C := by
  have h1 : (⌈|t|⌉₊ : ℝ) < |t| + 1 := Nat.ceil_lt_add_one (abs_nonneg t)
  have h2 := abs_nonneg t
  calc _ ≤ P * (2 * (1 + |t|)) ^ P * (1 + |t|) := by gcongr; linarith
    _ = P * 2 ^ P * (1 + |t|) ^ (P + 1) := by
        rw [Real.mul_rpow zero_le_two (by positivity), Real.rpow_add_one (by positivity)]
        ring
    _ ≤ _ := by gcongr; linarith

/-- The size of the curve for a shell of radius `ρ`. Here `a` is `(1 + |t|) ^ C`. -/
lemma exists_size {K R C a c' ρ : ℝ} (hc' : 0 < c') (hK : 0 ≤ K) (hR : 0 ≤ R) (ha : 1 ≤ a)
    (hC : 16 * (K + R + 1) / c' ≤ C) (h : C * a ≤ 2 * ρ) :
    ∃ m : ℕ, K * a ≤ m ∧ R ≤ m ∧ c' * ρ / 8 ≤ m ∧ 4 * (m : ℝ) ≤ c' * ρ := by
  have h3 : (K + R + 1) * a ≤ c' * ρ / 8 := by
    have h4 := (mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ a)).trans h
    have h5 := mul_le_mul_of_nonneg_left h4 hc'.le
    have h6 : c' * (16 * (K + R + 1) / c' * a) = 16 * ((K + R + 1) * a) := by field_simp
    linarith
  have h5 : K * a ≤ c' * ρ / 8 := by nlinarith
  have h6 : R ≤ c' * ρ / 8 := by nlinarith [mul_nonneg hK (by linarith : 0 ≤ a)]
  have h7 : 1 ≤ c' * ρ / 8 := by nlinarith [mul_nonneg hK (by linarith : 0 ≤ a)]
  have h8 := Nat.le_ceil (c' * ρ / 8)
  have h9 := Nat.ceil_lt_add_one (zero_le_one.trans h7)
  exact ⟨⌈c' * ρ / 8⌉₊, h5.trans h8, h6.trans h8, h8, by linarith⟩

lemma rate_lt {θ : ℝ} (hD : 0 < D) (hθ : 1 ≤ θ) : 8 * (1 / ((1 + 8 / D) * θ) ^ 2) < D := by
  have h0 : 0 < 8 / D := by positivity
  have h1 : 1 + 8 / D ≤ ((1 + 8 / D) * θ) ^ 2 :=
    (le_mul_of_one_le_right (by positivity) hθ).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hθ) two_ne_zero)
  have h2 : D * (1 + 8 / D) = D + 8 := by field_simp
  rw [mul_one_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The exponents of all pieces of one shell. Here `N` is the number of pieces. -/
lemma pieces_exponent_le {N c' K Q B C a t θ κ m : ℝ} (hN : 0 ≤ N) (hc' : 0 < c') (hD : 0 < D)
    (hK : 0 ≤ K) (hQ0 : 0 ≤ Q) (hB : 0 ≤ B) (ha : 1 ≤ a) (hθ : 1 ≤ θ) (hκ : 1 ≤ κ)
    (hm : c' * θ ^ 3 / 8 ≤ m) (hQ : Q * (1 + |t|) ≤ K * a)
    (hC : 6 + 2 * D + B * κ + N ≤ C) (hC' : (48 / c' + 1) * K ≤ C) :
    N + (6 * θ ^ 3 * (1 / (κ * θ) ^ 2 + Q * |t| / m) + Q + 2 * D + B * (κ * θ)) ≤
      2 * (C * θ + C * a) := by
  have hm0 : 0 < m := (by positivity : 0 < c' * θ ^ 3 / 8).trans_le hm
  have h1 : 6 * θ ^ 3 * (1 / (κ * θ) ^ 2) ≤ 6 * θ := by
    have h2 : θ ^ 3 * (1 / (κ * θ) ^ 2) = θ / κ ^ 2 := by field_simp
    have h3 : θ / κ ^ 2 ≤ θ := div_le_self (by linarith) (one_le_pow₀ hκ)
    linarith
  have hQt : 0 ≤ Q * |t| := by positivity
  have h2 : 6 * θ ^ 3 * (Q * |t| / m) ≤ 48 / c' * K * a := by
    have h3 : θ ^ 3 / m ≤ 8 / c' := by
      rw [div_le_div_iff₀ hm0 hc']
      linarith
    calc _ = 6 * (θ ^ 3 / m) * (Q * |t|) := by ring
      _ ≤ 6 * (8 / c') * (K * a) :=
          mul_le_mul (by linarith) (by linarith) hQt (by positivity)
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_right hC' (by linarith : 0 ≤ a)
  have h4 := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ θ)
  have h5 : N ≤ N * θ := le_mul_of_one_le_right hN hθ
  have h6 : D ≤ D * θ := le_mul_of_one_le_right hD.le hθ
  have h7 : 0 ≤ (48 / c' + 1) * K * a := by positivity
  have h8 : 0 ≤ (6 + 2 * D + B * κ + N) * θ := by positivity
  linarith

/-! ## The theorem -/

/-- **The continuation of one function.** The constant depends on `Ψ` only through `B`. -/
theorem exists_const_isFastContinuation (hcont : CurveContinuation) (henergy : CurveEnergyBound)
    (mol : Molecule) (hD : 0 < D) (hE : E = -(1 / 2) * D ^ 2) (j : Fin n) {c : ℝ} (hc : 0 < c)
    {B : ℝ} (hB : 1 ≤ B) : ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∀ Ψ : Config n → ℂ, IsLocalizedSolution mol E Ψ →
      (∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume) →
      (∀ ρ ≥ 1, eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ x) 2
        (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) ≤
          ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ)))) →
      (∀ θ ≥ 1, ∫ x, ‖Real.exp ((D - 1 / θ ^ 2) * ‖x‖) • Ψ x‖ ^ 2 ≤ Real.exp (B * θ)) →
        ∃ u, IsFastContinuation mol D j c C Ψ u := by
  classical
  obtain ⟨F, c', hc', hF⟩ := exists_finite_frames j hc
  choose P' hP' hpiece using fun T => exists_signedPiece hcont henergy mol hD hE T (17 / c') j
  obtain ⟨P₀, hP₀⟩ := (F.image P').exists_le
  set P := max P₀ 1 with hP
  have hP1 : 1 ≤ P := le_max_right _ _
  have hPT : ∀ T ∈ F, P' T ≤ P := fun T hT =>
    (hP₀ _ (Finset.mem_image_of_mem _ hT)).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, hW⟩ := exists_fastEnergy_bound mol j hc
  set R := ∑ b, ‖mol.position b‖ with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hRb : ∀ b, ‖mol.position b‖ ≤ R := fun b =>
    Finset.single_le_sum (f := fun b => ‖mol.position b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)
  set κ := 1 + 8 / D with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hD]
  set K := P * 2 ^ P with hK
  have hK0 : 0 < K := by positivity
  have p1 : 0 < 16 * (K + R + 1) / c' := by positivity
  have p2 : 0 < (48 / c' + 1) * K := by positivity
  have p3 : 0 < B * κ := by positivity
  refine ⟨C₁ + 16 * (K + R + 1) / c' + (P + 1) + (6 + 2 * D + B * κ + F.card) +
    (48 / c' + 1) * K, by linarith [Nat.cast_nonneg (α := ℝ) F.card],
    fun C hC Ψ hΨ hdecay hzero hsum => ?_⟩
  have p4 := Nat.cast_nonneg (α := ℝ) F.card
  have hC1 : C₁ ≤ C := by linarith
  have hC2 : 16 * (K + R + 1) / c' ≤ C := by linarith
  have hC3 : P + 1 ≤ C := by linarith
  have hC4 : 6 + 2 * D + B * κ + F.card ≤ C := by linarith
  have hC5 : (48 / c' + 1) * K ≤ C := by linarith
  have hC0 : 1 ≤ C := by linarith
  have hC6 : 16 / c' ≤ C := by
    refine le_trans ?_ hC2
    gcongr
    linarith
  -- the pieces
  let ι := {q : Bool × F × ℕ × ℕ // P * (1 + (q.2.2.2 : ℝ)) ^ P ≤ q.2.2.1 ∧ R ≤ q.2.2.1}
  have hpc : ∀ i : ι, ∃ O V, IsFastPiece D j Ψ (fastEnergy mol j)
      (curveSet j i.1.2.1.1 (17 / c') i.1.2.2.1) O (slopeSet i.1.1 i.1.2.2.2) V ∧
        HasShellBound D j Ψ (curveSet j i.1.2.1.1 (17 / c') i.1.2.2.1)
          (slopeSet i.1.1 i.1.2.2.2) (P * (1 + (i.1.2.2.2 : ℝ)) ^ P) i.1.2.2.1 V := by
    rintro ⟨⟨s, ⟨T, hT⟩, m, N⟩, h1, h2⟩
    have h3 : P' T * (1 + (N : ℝ)) ^ P' T ≤ P * (1 + (N : ℝ)) ^ P := by
      have h4 : (1 : ℝ) ≤ 1 + N := by linarith [Nat.cast_nonneg (α := ℝ) N]
      exact mul_le_mul (hPT T hT) (Real.rpow_le_rpow_of_exponent_le h4 (hPT T hT)) (by positivity)
        (by positivity)
    obtain ⟨O, V, h4, h5⟩ := hpiece T Ψ hΨ hdecay m N (Nat.cast_nonneg _) (h3.trans h1)
      (fun b => (hRb b).trans h2) s
    exact ⟨O, V, h4, h5.mono (Nat.cast_nonneg _) h3⟩
  choose O V hV hVb using hpc
  have hQ := fun t => estimate_le hP1 hC3 t
  have hQ' : ∀ t : ℝ, P * (1 + (⌈|t|⌉₊ : ℝ)) ^ P ≤ K * (1 + |t|) ^ C := fun t =>
    (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])).trans (hQ t)
  have ha : ∀ t : ℝ, 1 ≤ (1 + |t|) ^ C := fun t =>
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by linarith)
  have hslope : ∀ t : ℝ, t ∈ slopeSet (decide (0 ≤ t)) ⌈|t|⌉₊ := fun t =>
    ⟨decide_eq_true_iff, Nat.le_ceil _⟩
  -- the cover of a shell
  have hsize : ∀ t : ℝ, ∀ ρ ≥ 1, (fastRegion j c C t ∩ fastShell j ρ).Nonempty → ∃ m : ℕ,
      P * (1 + (⌈|t|⌉₊ : ℝ)) ^ P ≤ m ∧ R ≤ m ∧ c' * ρ / 8 ≤ m ∧ ∀ x ∈ fastRegion j c C t ∩
        fastShell j ρ, ∃ T ∈ F, x ∈ curveSet j T (17 / c') m := by
    rintro t ρ hρ ⟨x, ⟨-, -, h1, -⟩, -, h2⟩
    obtain ⟨m, m1, m2, m3, m4⟩ := exists_size hc' hK0.le hR0 (ha t) hC2 (h1.le.trans h2)
    exact ⟨m, (hQ' t).trans m1, m2, m3, fun x hx =>
      exists_mem_curveSet hc' hF hC6 (by linarith) m3 m4 hx⟩
  refine exists_isFastContinuation (mol := mol) hC0 hV (fun t x hx => ?_)
    (fun t => (measurable_fastEnergy mol t).aestronglyMeasurable) (fun t x hx => hW C hC1 t x hx)
    hzero fun t ρ hρ => ?_
  · have h1 : 1 ≤ ‖others j x‖ := by
      have h2 := hx.2.2.1
      nlinarith [ha t]
    have h2 : x ∈ fastRegion j c C t ∩ fastShell j ‖others j x‖ :=
      ⟨hx, le_rfl, by linarith⟩
    obtain ⟨m, m1, m2, -, m4⟩ := hsize t _ h1 ⟨x, h2⟩
    obtain ⟨T, hT, hTx⟩ := m4 x h2
    exact ⟨⟨(decide (0 ≤ t), ⟨T, hT⟩, m, ⌈|t|⌉₊), m1, m2⟩, hslope t, hTx⟩
  · by_cases hne : (fastRegion j c C t ∩ fastShell j ρ).Nonempty
    swap
    · exact ⟨∅, by simp, by simp [not_nonempty_iff_eq_empty.1 hne], by simp⟩
    obtain ⟨m, m1, m2, m3, m4⟩ := hsize t ρ hρ hne
    let I : F → ι := fun T => ⟨(decide (0 ≤ t), T, m, ⌈|t|⌉₊), m1, m2⟩
    refine ⟨Finset.univ.image I, fun i hi => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hi
      exact hslope t
    · obtain ⟨T, hT, hTx⟩ := m4 x hx
      exact mem_iUnion₂.2 ⟨I ⟨T, hT⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hTx⟩
    set θ := ρ ^ (1 / 3 : ℝ) with hθ
    have hθ1 : 1 ≤ θ := Real.one_le_rpow hρ (by norm_num)
    have hθ3 : θ ^ 3 = ρ := by
      rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hexp := pieces_exponent_le p4 hc' hD hK0.le (by positivity) (zero_le_one.trans hB) (ha t)
      hθ1 hκ1
      (hθ3.symm ▸ m3) (hQ t) hC4 hC5
    rw [hθ3] at hexp
    have hle : ∀ i ∈ Finset.univ.image I, ∫⁻ x in curveSet j i.1.2.1.1 (17 / c') i.1.2.2.1 ∩
        fastShell j ρ, ‖Real.exp (D * ‖others j x‖) • V i (1 - t * Complex.I) x‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.exp (6 * ρ * (1 / (κ * θ) ^ 2 +
            P * (1 + (⌈|t|⌉₊ : ℝ)) ^ P * |t| / m) + P * (1 + (⌈|t|⌉₊ : ℝ)) ^ P + 2 * D) *
              Real.exp (B * (κ * θ))) := fun i hi => by
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hi
      exact hVb (I T) t (hslope t) _ _ ρ (by positivity) (rate_lt hD hθ1)
        (hsum _ (hκ1.trans (le_mul_of_one_le_right (by linarith) hθ1))) hρ
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
    have h1 : ((Finset.univ.image I).card : ℝ) ≤ Real.exp F.card := by
      have h2 : (Finset.univ.image I).card ≤ F.card :=
        Finset.card_image_le.trans_eq (Fintype.card_coe F)
      have h3 : ((Finset.univ.image I).card : ℝ) ≤ F.card := by exact_mod_cast h2
      linarith [Real.add_one_le_exp (F.card : ℝ)]
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hexp.trans_eq (by push_cast; rfl))

/-- **Continuation in the common scale of all electrons but one.** -/
theorem fastContinuation : FastContinuation := by
  intro mol hmol n E D Ψ hn hΨ hD hE hdecay j c hc
  obtain ⟨C₁, hC₁, h1⟩ := shellBound mol hmol n E D Ψ hn hΨ hD hE hdecay
  choose B' hB' h2 using fun σ => exists_integral_exp_le hD hC₁ (fun r hr => hdecay r hr σ) (h1 σ)
  obtain ⟨B₀, hB₀⟩ := (Finset.univ.image B').exists_le
  obtain ⟨C₂, hC₂, h3⟩ := exists_const_isFastContinuation curveContinuation curveEnergyBound mol hD hE j hc
    (le_max_right B₀ 1)
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun σ => h3 _ (le_max_right _ _) (Ψ σ)
    (hΨ.solution σ) (fun r hr => hdecay r hr σ) (fun ρ hρ => (h1 σ ρ hρ).trans ?_)
      fun θ hθ => (h2 σ θ hθ).trans ?_⟩
  · have : 0 ≤ ρ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    gcongr
    exact le_max_left _ _
  · have := (hB₀ _ (Finset.mem_image_of_mem B' (Finset.mem_univ σ))).trans (le_max_left B₀ 1)
    gcongr

end MolecularGround
