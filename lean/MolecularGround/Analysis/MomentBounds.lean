module

public import MolecularGround.Analysis.MomentEquation

/-!
# Bounds for a system of moments

The moments `I_{ijkq}(κ) = ∫ |y|^{q-1} e^{-κ|y|} (ζ·y)^i (ζ̄·y)^j (n·y)^k u(y) dy` of a solution of
the Schrödinger equation solve a triangular system. This file bounds all of them at once. The size
that belongs to them is `κ^{-(2 + 2i + k + q + N)}`, where `N` counts how strongly `u` vanishes on
the null line `ζ·y = n·y = 0`. It may be different for even and for odd `k`.
-/

open Filter Topology Set

@[expose] public noncomputable section

namespace MolecularGround

variable {P : Type*} {κc A : P → ℝ}

/-- `f_p(κ)` is at most `C A_p (κ / κ_c)^θ κ^{-E}` for `κ ≥ κ_c`, when `κ_c` is large. -/
def IsSmall (κc A : P → ℝ) (θ E : ℝ) (f : P → ℝ → ℂ) : Prop :=
  ∃ κ₀ C : ℝ, 1 ≤ κ₀ ∧ 0 ≤ C ∧ ∀ p, κ₀ ≤ κc p → ∀ κ, κc p ≤ κ →
    ‖f p κ‖ ≤ C * A p * ((κ / κc p) ^ θ * κ ^ (-E))

namespace IsSmall

variable {θ θ' E E' : ℝ} {f g : P → ℝ → ℂ}

lemma add (hf : IsSmall κc A θ E f) (hg : IsSmall κc A θ E g) :
    IsSmall κc A θ E fun p κ => f p κ + g p κ := by
  obtain ⟨κ₁, C₁, h1, hC₁, hf⟩ := hf
  obtain ⟨κ₂, C₂, h2, hC₂, hg⟩ := hg
  refine ⟨max κ₁ κ₂, C₁ + C₂, h1.trans (le_max_left _ _), by positivity, fun p hp κ hκ => ?_⟩
  refine (norm_add_le _ _).trans ((add_le_add (hf p ((le_max_left _ _).trans hp) κ hκ)
    (hg p ((le_max_right _ _).trans hp) κ hκ)).trans (le_of_eq (by ring)))

lemma const_mul (hf : IsSmall κc A θ E f) (c : ℂ) : IsSmall κc A θ E fun p κ => c * f p κ := by
  obtain ⟨κ₁, C₁, h1, hC₁, hf⟩ := hf
  refine ⟨κ₁, ‖c‖ * C₁, h1, by positivity, fun p hp κ hκ => ?_⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hf p hp κ hκ) (norm_nonneg c)).trans (le_of_eq (by ring))

lemma zero : IsSmall κc A θ E fun _ _ => 0 :=
  ⟨1, 0, le_rfl, le_rfl, fun p _ κ _ => by simp⟩

lemma sum {ι : Type*} (s : Finset ι) {f : ι → P → ℝ → ℂ} (h : ∀ i ∈ s, IsSmall κc A θ E (f i)) :
    IsSmall κc A θ E fun p κ => ∑ i ∈ s, f i p κ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma congr (hf : IsSmall κc A θ E f) {κ₀ : ℝ}
    (h : ∀ p, κ₀ ≤ κc p → ∀ κ, κc p ≤ κ → g p κ = f p κ) : IsSmall κc A θ E g := by
  obtain ⟨κ₁, C₁, h1, hC₁, hf⟩ := hf
  refine ⟨max κ₁ κ₀, C₁, h1.trans (le_max_left _ _), hC₁, fun p hp κ hκ => ?_⟩
  rw [h p ((le_max_right _ _).trans hp) κ hκ]
  exact hf p ((le_max_left _ _).trans hp) κ hκ

/-- A loss in the factor `κ / κ_c` is paid by a gain in the power of `κ`. -/
lemma mono (hA : ∀ p, 0 ≤ A p) (hf : IsSmall κc A θ E f) (hE : E' ≤ E) (hθ : θ - θ' ≤ E - E') :
    IsSmall κc A θ' E' f := by
  obtain ⟨κ₁, C₁, h1, hC₁, hf⟩ := hf
  refine ⟨κ₁, C₁, h1, hC₁, fun p hp κ hκ => (hf p hp κ hκ).trans ?_⟩
  have hκc : 1 ≤ κc p := h1.trans hp
  have hκc0 : 0 < κc p := by linarith
  have hκ0 : 0 < κ := by linarith
  have hr : 1 ≤ κ / κc p := (one_le_div hκc0).2 hκ
  have hr0 : 0 < κ / κc p := by linarith
  have hrκ : κ / κc p ≤ κ := div_le_self hκ0.le hκc
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁ (hA p))
  have h2 : (κ / κc p) ^ (θ - θ') ≤ κ ^ (E - E') := by
    rcases le_total (θ - θ') 0 with h | h
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hr h).trans
        (Real.one_le_rpow (by linarith) (by linarith))
    · exact (Real.rpow_le_rpow hr0.le hrκ h).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ)
  calc (κ / κc p) ^ θ * κ ^ (-E)
      = (κ / κc p) ^ θ' * κ ^ (-E) * (κ / κc p) ^ (θ - θ') := by
        rw [mul_right_comm, ← Real.rpow_add hr0]; ring_nf
    _ ≤ (κ / κc p) ^ θ' * κ ^ (-E) * κ ^ (E - E') := by gcongr
    _ = (κ / κc p) ^ θ' * κ ^ (-E') := by
        rw [mul_assoc, ← Real.rpow_add hκ0]; ring_nf

/-- The same bound in the form that the equation of the moments uses. -/
lemma eq_rpow {κ κc : ℝ} (hκc : 0 < κc) (hκ : 0 < κ) (θ E : ℝ) :
    (κ / κc) ^ θ * κ ^ (-E) = κc ^ (-θ) * κ ^ (-(E - θ)) := by
  rw [Real.div_rpow hκ.le hκc.le, Real.rpow_neg hκc.le, neg_sub, sub_eq_add_neg θ E,
    Real.rpow_add hκ]
  ring

/-- A small source, with the powers of `κ_c` and of `κ` apart. -/
lemma source {S : P → ℝ → ℂ} (hS : IsSmall κc A θ (E - 1) S) :
    ∃ κ₀ C : ℝ, 1 ≤ κ₀ ∧ 0 ≤ C ∧ ∀ p, κ₀ ≤ κc p → ∀ κ, κc p ≤ κ →
      ‖S p κ‖ ≤ C * A p * κc p ^ (-θ) * κ ^ (1 - (E - θ)) := by
  obtain ⟨κ₁, C₁, h1, hC₁, hS⟩ := hS
  refine ⟨κ₁, C₁, h1, hC₁, fun p hp κ hκ => (hS p hp κ hκ).trans (le_of_eq ?_)⟩
  rw [eq_rpow (by linarith) (by linarith), ← mul_assoc]
  ring_nf

/-- The bound for a solution of the equation of the moments. -/
theorem of_equation {γ Z : ℝ} (hγ : 1 ≤ γ) {y S : P → ℝ → ℂ} {κ₀ : ℝ}
    (heq : ∀ p, κ₀ ≤ κc p → MomentEquation γ Z (κc p) (y p) (S p))
    (hS : IsSmall κc A θ (E - 1) S) (hgap : E - θ ≠ 2 * γ)
    (hlim : 2 * γ < E - θ → ∃ κ₁, ∀ p, κ₁ ≤ κc p →
      Tendsto (fun κ : ℝ => κ ^ (2 * γ) • y p κ) atTop (𝓝 0)) :
    IsSmall κc A θ E y := by
  obtain ⟨κ₂, C₂, h2, hC₂, hS⟩ := hS.source
  rcases lt_or_gt_of_ne hgap with h | h
  · obtain ⟨κ₃, C₃, h3, hC₃, hy⟩ := exists_moment_bound (Z := Z) (by linarith) h
    refine ⟨max κ₀ (max κ₂ κ₃), C₃ * C₂, h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      by positivity, fun p hp κ hκ => ?_⟩
    have hp2 := (le_max_right _ _).trans hp
    refine (hy (κc p) ((le_max_right _ _).trans hp2) _ (y p) (S p)
      (heq p ((le_max_left _ _).trans hp)) (hS p ((le_max_left _ _).trans hp2)) κ hκ).trans ?_
    have : 0 < κc p := by linarith [(le_max_left _ _).trans hp2]
    rw [eq_rpow this (by linarith)]
    exact le_of_eq (by ring)
  · obtain ⟨κ₁, hlim⟩ := hlim h
    obtain ⟨κ₃, C₃, h3, hC₃, hy⟩ := exists_moment_limit (Z := Z) hγ h
    refine ⟨max κ₁ (max κ₀ (max κ₂ κ₃)), C₃ * C₂, h2.trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))), by positivity, fun p hp κ hκ => ?_⟩
    have hp1 := (le_max_right _ _).trans hp
    have hp2 := (le_max_right _ _).trans hp1
    obtain ⟨T, hT, -, hT0⟩ := hy (κc p) ((le_max_right _ _).trans hp2) _ (y p) (S p)
      (heq p ((le_max_left _ _).trans hp1)) (hS p ((le_max_left _ _).trans hp2))
    refine (hT0 (tendsto_nhds_unique hT (hlim p ((le_max_left _ _).trans hp))) κ hκ).trans ?_
    have : 0 < κc p := by linarith [(le_max_left _ _).trans hp2]
    rw [eq_rpow this (by linarith)]
    exact le_of_eq (by ring)

/-- If the source decays fast, then `κ^{2γ} y` has a limit, and it is small. -/
theorem exists_limit {γ Z : ℝ} (hγ : 1 ≤ γ) {y S : P → ℝ → ℂ} {κ₀ : ℝ}
    (heq : ∀ p, κ₀ ≤ κc p → MomentEquation γ Z (κc p) (y p) (S p))
    (hS : IsSmall κc A θ (E - 1) S) (hgap : 2 * γ < E - θ) :
    ∃ κ₁ C : ℝ, 1 ≤ κ₁ ∧ 0 ≤ C ∧ ∀ p, κ₁ ≤ κc p → ∃ T : ℂ,
      Tendsto (fun κ : ℝ => κ ^ (2 * γ) • y p κ) atTop (𝓝 T) ∧
        ‖T‖ ≤ C * A p * κc p ^ (2 * γ - E) := by
  obtain ⟨κ₂, C₂, h2, hC₂, hS⟩ := hS.source
  obtain ⟨κ₃, C₃, h3, hC₃, hy⟩ := exists_moment_limit (Z := Z) hγ hgap
  refine ⟨max κ₀ (max κ₂ κ₃), C₃ * C₂, h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
    by positivity, fun p hp => ?_⟩
  have hp2 := (le_max_right _ _).trans hp
  obtain ⟨T, hT, hTn, -⟩ := hy (κc p) ((le_max_right _ _).trans hp2) _ (y p) (S p)
    (heq p ((le_max_left _ _).trans hp)) (hS p ((le_max_left _ _).trans hp2))
  refine ⟨T, hT, hTn.trans (le_of_eq ?_)⟩
  have : 0 < κc p := by linarith [(le_max_left _ _).trans hp2]
  rw [show 2 * γ - E = -θ + (2 * γ - (E - θ)) by ring, Real.rpow_add this]
  ring

/-- A fixed function of `κ` that decays, as a source for all large `κ_c`. -/
lemma of_decay {f : ℝ → ℂ} {K α : ℝ} (hK : 1 ≤ K)
    (hθ : -α ≤ θ) (hf : f =O[atTop] fun κ : ℝ => κ ^ (-(E + α))) :
    IsSmall κc (fun p => K * κc p ^ (-α)) θ E fun _ => f := by
  obtain ⟨C, hC, h⟩ := hf.exists_pos
  obtain ⟨κ₀, h⟩ := eventually_atTop.1 h.bound
  refine ⟨max 1 κ₀, C, le_max_left _ _, hC.le, fun p hp κ hκ => ?_⟩
  have h1 := (le_max_left _ _).trans hp
  have h0 : 0 < κc p := by linarith
  have hκ0 : 0 < κ := by linarith
  refine (h κ (((le_max_right _ _).trans hp).trans hκ)).trans ?_
  rw [mul_assoc, Real.norm_of_nonneg (Real.rpow_nonneg hκ0.le _)]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h2 : κ ^ (-α) = κc p ^ (-α) * (κ / κc p) ^ (-α) := by
    rw [← Real.mul_rpow h0.le (by positivity), mul_div_cancel₀ _ h0.ne']
  calc κ ^ (-(E + α)) = κ ^ (-α) * κ ^ (-E) := by
        rw [← Real.rpow_add hκ0]; ring_nf
    _ ≤ κc p ^ (-α) * (κ / κc p) ^ θ * κ ^ (-E) := by
        rw [h2]
        gcongr
        exact (one_le_div h0).2 hκ
    _ ≤ K * (κc p ^ (-α) * (κ / κc p) ^ θ * κ ^ (-E)) :=
        le_mul_of_one_le_left (by positivity) hK
    _ = _ := by ring

lemma mono_weight {A' : P → ℝ} (h : IsSmall κc A θ E f)
    (hA : ∀ p, 1 ≤ κc p → A p ≤ A' p) : IsSmall κc A' θ E f := by
  obtain ⟨κ₀, C, h1, hC, h⟩ := h
  refine ⟨κ₀, C, h1, hC, fun p hp κ hκ => (h p hp κ hκ).trans ?_⟩
  have h2 := hA p (h1.trans hp)
  have h3 : 0 ≤ (κ / κc p) ^ θ * κ ^ (-E) := by
    have : 0 < κc p := by linarith
    have : 0 < κ := by linarith
    positivity
  gcongr

end IsSmall

/-- The moments `I_{ijkq}` and their derivatives solve the triangular system that belongs to a
solution of the Schrödinger equation at a nucleus of the charge `Z`. -/
structure IsMomentSystem (Z : ℝ) (κc : P → ℝ) (I W : P → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ) : Prop where
  hasDerivAt : ∀ p i j k q κ, κc p ≤ κ → HasDerivAt (I p i j k q) (-I p i j k (q + 1) κ) κ
  eq : ∀ p i j k q κ, κc p ≤ κ →
    ((κ ^ 2 - κc p ^ 2) / 2) • -I p i j k (q + 1) κ +
        ((i + j + k + 1 + q) * κ - Z) • I p i j k q κ =
      (q * (i + j + k + 1 + (q - 1) / 2) : ℂ) * I p i j k (q - 1) κ +
      ((2 * i * j : ℂ) * I p (i - 1) (j - 1) k (q + 1) κ +
      ((k * (k - 1) / 2 : ℂ) * I p i j (k - 2) (q + 1) κ + W p i j k q κ))

/-- The exponent of the size of the moments. `L` counts how much has been proved so far. -/
def momentSize (N : ℕ → ℕ) (L : ℤ) (i j k q : ℕ) : ℝ :=
  min (2 + 2 * i + k + q + N k) (q + (i + j + k) + 1 / 2 + L)

/-- The moments that see the order of vanishing are a little smaller, the others a little larger. -/
def momentTier (N : ℕ → ℕ) (j k q : ℕ) : ℝ := if 2 * j + k + q < N k then -(1 / 4) else 1 / 4

section Bounds

variable {N : ℕ → ℕ} {L : ℤ} {Z : ℝ} {I W : P → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ}

lemma momentTier_le {j k q j' k' q' : ℕ} (hN : N k' = N k)
    (h : 2 * j' + k' + q' ≤ 2 * j + k + q) : momentTier N j' k' q' ≤ momentTier N j k q := by
  unfold momentTier
  split_ifs <;> first | omega | norm_num

lemma momentSize_sub_ne (i j k q : ℕ) :
    momentSize N L i j k q - momentTier N j k q ≠ 2 * (i + j + k + 1 + q) := by
  intro h
  have h1 : momentTier N j k q = -(1 / 4) ∨ momentTier N j k q = 1 / 4 := by
    unfold momentTier; split_ifs <;> simp
  have h2 : ∀ n : ℤ, (4 * n : ℝ) ≠ 1 ∧ (4 * n : ℝ) ≠ -1 := fun n =>
    ⟨by exact_mod_cast (by omega : 4 * n ≠ 1), by exact_mod_cast (by omega : 4 * n ≠ -1)⟩
  have h3 : ∀ n : ℤ, (2 * n : ℝ) ≠ 1 ∧ (2 * n : ℝ) ≠ -1 := fun n =>
    ⟨by exact_mod_cast (by omega : 2 * n ≠ 1), by exact_mod_cast (by omega : 2 * n ≠ -1)⟩
  unfold momentSize at h
  rcases min_choice (2 + 2 * i + k + q + N k : ℝ) (q + (i + j + k) + 1 / 2 + L) with h4 | h4 <;>
    rw [h4] at h
  · have h5 := h2 (2 + 2 * i + k + q + N k - 2 * (i + j + k + 1 + q))
    push_cast at h5
    rcases h1 with h1 | h1 <;> rw [h1] at h
    · exact h5.2 (by linarith)
    · exact h5.1 (by linarith)
  · have h5 := h3 (2 * (q + (i + j + k) + L - 2 * (i + j + k + 1 + q)) + 1)
    push_cast at h5
    rcases h1 with h1 | h1 <;> rw [h1] at h
    · exact h5.2 (by linarith)
    · exact h5.1 (by linarith)

lemma momentSize_succ (N : ℕ → ℕ) (L : ℤ) (i j k q : ℕ) :
    momentSize N L i j k (q + 1) - 1 = momentSize N L i j k q := by
  unfold momentSize
  rw [← min_sub_sub_right]
  push_cast
  congr 1 <;> ring

lemma momentSize_lower (N : ℕ → ℕ) (L : ℤ) (i j k q : ℕ) :
    momentSize N L (i + 1) (j + 1) k q - 1 = momentSize N L i j k (q + 1) := by
  unfold momentSize
  rw [← min_sub_sub_right]
  push_cast
  congr 1 <;> ring

lemma momentSize_lower' (hN : ∀ k, N (k + 2) = N k) (i j k q : ℕ) :
    momentSize N L i j (k + 2) q - 1 = momentSize N L i j k (q + 1) := by
  unfold momentSize
  rw [← min_sub_sub_right, hN]
  push_cast
  congr 1 <;> ring

/-- One derivative of a small solution is small at infinity. -/
lemma tendsto_of_equation {γ E Z κc C : ℝ} {y y₁ S : ℝ → ℂ} (hκc : 1 ≤ κc)
    (heq : ∀ κ, κc ≤ κ → ((κ ^ 2 - κc ^ 2) / 2) • -y₁ κ + (γ * κ - Z) • y κ = S κ)
    (hy : ∀ κ, κc ≤ κ → ‖y κ‖ ≤ C * κ ^ (-E)) (hS : ∀ κ, κc ≤ κ → ‖S κ‖ ≤ C * κ ^ (1 - E))
    {g : ℝ} (hg : g < E + 1) : Tendsto (fun κ : ℝ => κ ^ g • y₁ κ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun κ : ℝ => 3 * (|γ| + |Z| + 1) * C * κ ^ (-(E + 1 - g))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < E + 1 - g by linarith)).const_mul
      (3 * (|γ| + |Z| + 1) * C)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (2 * κc)] with κ hκ
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have h1 : ‖((κ ^ 2 - κc ^ 2) / 2) • y₁ κ‖ ≤ (|γ| + |Z| + 1) * C * κ ^ (1 - E) := by
    have h2 : ((κ ^ 2 - κc ^ 2) / 2) • y₁ κ = (γ * κ - Z) • y κ - S κ := by
      rw [← heq κ (by linarith), smul_neg]; abel
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    have h3 : |γ * κ - Z| ≤ (|γ| + |Z|) * κ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hκ0]
      nlinarith [abs_nonneg Z]
    have h4 : κ ^ (1 - E) = κ * κ ^ (-E) := by
      rw [sub_eq_add_neg, Real.rpow_add hκ0, Real.rpow_one]
    have h5 : ‖(γ * κ - Z) • y κ‖ ≤ (|γ| + |Z|) * κ * (C * κ ^ (-E)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h3 (hy κ (by linarith)) (norm_nonneg _) (by positivity)
    have h6 := hS κ (by linarith)
    rw [h4] at h6 ⊢
    linarith
  have h7 : κ ^ 2 / 3 ≤ (κ ^ 2 - κc ^ 2) / 2 := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg (by nlinarith)] at h1
  have h8 : κ ^ 2 / 3 * ‖y₁ κ‖ ≤ (|γ| + |Z| + 1) * C * κ ^ (1 - E) :=
    (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)).trans h1
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hκ0.le _)]
  have h9 : κ ^ (-(E + 1 - g)) = κ ^ g * (κ ^ (1 - E) / κ ^ 2) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hκ0, ← Real.rpow_add hκ0]; ring_nf
  rw [h9]
  calc κ ^ g * ‖y₁ κ‖ = κ ^ g * (3 * (κ ^ 2 / 3 * ‖y₁ κ‖) / κ ^ 2) := by field_simp
    _ ≤ κ ^ g * (3 * ((|γ| + |Z| + 1) * C * κ ^ (1 - E)) / κ ^ 2) := by gcongr
    _ = _ := by ring

/-- **The bound for all moments.** The sources of the system have the size that belongs to them. The
moments that see less than the order `N` have no homogeneous part. Then all moments have the size
that belongs to them. -/
theorem IsMomentSystem.isSmall (h : IsMomentSystem Z κc I W) (hA : ∀ p, 0 ≤ A p)
    (hN : ∀ k, N (k + 2) = N k)
    (hW : ∀ i j k q, IsSmall κc A (momentTier N j k q) (momentSize N L i j k q - 1)
      fun p κ => W p i j k q κ)
    (hT : ∀ i j k : ℕ, 2 * j + k < N k → (i + j + k + 2 : ℤ) ≤ L → ∃ κ₁, ∀ p, κ₁ ≤ κc p →
      Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • I p i j k 0 κ) atTop (𝓝 0))
    (i j k q : ℕ) :
    IsSmall κc A (momentTier N j k q) (momentSize N L i j k q) fun p κ => I p i j k q κ := by
  induction hn : i + j + k using Nat.strong_induction_on generalizing i j k q with
  | _ n ihn =>
  -- the moments of lower degree
  have hlow : ∀ q, IsSmall κc A (momentTier N j k q) (momentSize N L i j k q - 1) fun p κ =>
      (2 * i * j : ℂ) * I p (i - 1) (j - 1) k (q + 1) κ +
      ((k * (k - 1) / 2 : ℂ) * I p i j (k - 2) (q + 1) κ + W p i j k q κ) := by
    intro q
    refine IsSmall.add ?_ (IsSmall.add ?_ (hW i j k q))
    · rcases i with _ | i
      · simpa using IsSmall.zero
      rcases j with _ | j
      · simpa using IsSmall.zero
      refine ((ihn (i + j + k) (by omega) i j k (q + 1) rfl).mono hA
        (momentSize_lower N L i j k q).le ?_).const_mul _
      rw [momentSize_lower, sub_self, sub_nonpos]
      exact momentTier_le rfl (by omega)
    · rcases k with _ | _ | k
      · simpa using IsSmall.zero
      · simpa using IsSmall.zero
      refine ((ihn (i + j + k) (by omega) i j k (q + 1) rfl).mono hA
        (momentSize_lower' hN i j k q).le ?_).const_mul _
      rw [momentSize_lower' hN, sub_self, sub_nonpos]
      exact momentTier_le (hN k).symm (by omega)
  induction q using Nat.strong_induction_on with
  | _ q ihq =>
  -- the whole source
  set S : ℕ → P → ℝ → ℂ := fun q p κ =>
      (q * (i + j + k + 1 + (q - 1) / 2) : ℂ) * I p i j k (q - 1) κ +
      ((2 * i * j : ℂ) * I p (i - 1) (j - 1) k (q + 1) κ +
      ((k * (k - 1) / 2 : ℂ) * I p i j (k - 2) (q + 1) κ + W p i j k q κ)) with hSdef
  have hS : ∀ q' ≤ q, IsSmall κc A (momentTier N j k q') (momentSize N L i j k q' - 1) (S q') := by
    intro q' hq'
    refine IsSmall.add ?_ (hlow q')
    rcases q' with _ | q'
    · simpa using IsSmall.zero
    · refine ((ihq q' (by omega)).mono hA (momentSize_succ N L i j k q').le ?_).const_mul _
      rw [momentSize_succ, sub_self, sub_nonpos]
      exact momentTier_le rfl (by omega)
  have heq : ∀ (q : ℕ) p, 1 ≤ κc p → MomentEquation (i + j + k + 1 + q) Z (κc p)
      (fun κ => I p i j k q κ) (S q p) := fun q p _ =>
    ⟨fun κ hκ => (h.hasDerivAt p i j k q κ hκ).differentiableAt, fun κ hκ => by
      rw [(h.hasDerivAt p i j k q κ hκ).deriv]
      exact h.eq p i j k q κ hκ⟩
  have hγ1 : (1 : ℝ) ≤ i + j + k + 1 + q := by
    have : (0 : ℝ) ≤ i + j + k + q := by positivity
    linarith
  refine IsSmall.of_equation hγ1 (heq q) (hS q le_rfl) (momentSize_sub_ne i j k q) fun hγ => ?_
  have hlt : 2 * j + k + q < N k := by
    by_contra hcon
    have h1 : momentTier N j k q = 1 / 4 := ite_eq_right hcon
    have h2 : momentSize N L i j k q ≤ 2 + 2 * i + k + q + N k := min_le_left _ _
    have h3 : (N k : ℝ) ≤ 2 * j + k + q := by exact_mod_cast not_lt.1 hcon
    linarith
  rcases q with _ | q
  · have hL : (i + j + k + 2 : ℤ) ≤ L := by
      by_contra hcon
      have h1 : momentSize N L i j k 0 ≤ (0 : ℕ) + (i + j + k) + 1 / 2 + L := min_le_right _ _
      have h2 : (L : ℝ) + 1 ≤ i + j + k + 2 := by exact_mod_cast not_le.1 hcon
      have h3 : momentTier N j k 0 = -(1 / 4) := ite_eq_left hlt
      rw [h3] at hγ
      push_cast at hγ h1
      linarith
    obtain ⟨κ₁, h1⟩ := hT i j k (by omega) hL
    exact ⟨κ₁, fun p hp => by simpa using h1 p hp⟩
  have hθ : ∀ q' ≤ q + 1, momentTier N j k q' = -(1 / 4) := fun q' hq' => by
    unfold momentTier; rw [ite_eq_left (by omega)]
  have h1 := (hS q (by omega)).source
  have h2 := IsSmall.source (E := momentSize N L i j k q + 1)
    (by simpa using ihq q (by omega))
  obtain ⟨κ₁, C₁, h11, hC₁, h1⟩ := h1
  obtain ⟨κ₂, C₂, h22, hC₂, h2⟩ := h2
  refine ⟨max κ₁ κ₂, fun p hp => ?_⟩
  have hp1 := (le_max_left _ _).trans hp
  have hp2 := (le_max_right _ _).trans hp
  have hκ1 := h11.trans hp1
  set B := A p * κc p ^ (-momentTier N j k q) with hB
  have hB0 : 0 ≤ B := mul_nonneg (hA p) (Real.rpow_nonneg (by linarith) _)
  refine tendsto_of_equation (γ := i + j + k + 1 + q) (Z := Z) (κc := κc p) (y := I p i j k q)
    (S := S q p) (C := max C₁ C₂ * B) (E := momentSize N L i j k q - momentTier N j k q) hκ1
    (fun κ hκ => h.eq p i j k q κ hκ) (fun κ hκ => ?_) (fun κ hκ => ?_) ?_
  · refine (h2 p hp2 κ hκ).trans ?_
    have h3 : 0 ≤ κ ^ (-(momentSize N L i j k q - momentTier N j k q)) :=
      Real.rpow_nonneg (by linarith) _
    rw [show 1 - (momentSize N L i j k q + 1 - momentTier N j k q) =
      -(momentSize N L i j k q - momentTier N j k q) by ring, mul_assoc C₂]
    gcongr
    exact le_max_right _ _
  · refine (h1 p hp1 κ hκ).trans ?_
    have h3 : 0 ≤ κ ^ (1 - (momentSize N L i j k q - momentTier N j k q)) :=
      Real.rpow_nonneg (by linarith) _
    rw [mul_assoc C₁]
    gcongr
    exact le_max_left _ _
  · rw [hθ _ le_rfl] at hγ
    rw [hθ q (by omega)]
    have h4 := momentSize_succ N L i j k q
    push_cast at hγ ⊢
    linarith

end Bounds

end MolecularGround
