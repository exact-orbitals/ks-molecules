module

public import MolecularGround.Analysis.WaveDecay
public import MolecularGround.Analysis.Rotation
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Decay against waves in all directions

Let `V₁, …, V_s` be linear vector fields with `∑ cᵥ ⟨η, V_v x⟩² = |η|² |x|²`. If the values of a
functional on the waves with the amplitudes `⟨η, V_v x⟩^{2N} b` decay like `ρ^{-N}` for every `v`,
then so do its values on the waves with every amplitude `b` (`exists_wave_le_of_fields`): a power
of the sum is a sum of products, and each of them contains a high power of one factor. The rotations
in the planes of two coordinates and the dilations are such fields (`sum_field_sq`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Real

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 K : Set (EuclideanSpace ℝ ι)}

/-! ## Bounded factors -/

/-- The products of test functions with the functions `F η` have bounded derivatives, uniformly in
`η` with `|η| ≤ 1`. -/
def IsBoundedFactor (𝒞 K : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ (η : EuclideanSpace ℝ ι) (a : OpenTest 𝒞) (M : ℝ), ‖η‖ ≤ 1 →
    (∀ x ∉ K, a x = 0) → DerivBound k M a → ∃ a' : OpenTest 𝒞, (∀ x, a' x = F η x * a x) ∧
      (∀ x ∉ K, a' x = 0) ∧ DerivBound k (C * M) a'

namespace IsBoundedFactor

variable {F G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}

lemma one : IsBoundedFactor 𝒞 K 1 := fun k =>
  ⟨1, zero_le_one, fun _ a M _ ha hM => ⟨a, fun x => by simp, ha, by rwa [one_mul]⟩⟩

lemma mul (hF : IsBoundedFactor 𝒞 K F) (hG : IsBoundedFactor 𝒞 K G) :
    IsBoundedFactor 𝒞 K (F * G) := fun k => by
  obtain ⟨C, hC, h1⟩ := hF k
  obtain ⟨C', hC', h2⟩ := hG k
  refine ⟨C * C', by positivity, fun η a M hη ha hM => ?_⟩
  obtain ⟨a', h3, h4, h5⟩ := h2 η a M hη ha hM
  obtain ⟨a'', h6, h7, h8⟩ := h1 η a' _ hη h4 h5
  exact ⟨a'', fun x => by rw [h6, h3, Pi.mul_apply, Pi.mul_apply, mul_assoc], h7, by
    rwa [mul_assoc]⟩

lemma pow (hF : IsBoundedFactor 𝒞 K F) (n : ℕ) : IsBoundedFactor 𝒞 K (F ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hF

lemma prod {κ : Type*} (s : Finset κ) {F : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    (hF : ∀ i, IsBoundedFactor 𝒞 K (F i)) : IsBoundedFactor 𝒞 K (∏ i ∈ s, F i) :=
  Finset.prod_induction F _ (fun _ _ h h' => h.mul h') one fun i _ => hF i

lemma phase (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsBoundedFactor 𝒞 K fun η x => ⟪η, V x⟫_ℝ := fun k => by
  obtain ⟨C, hC, h1⟩ := exists_derivBound_phase h𝒞 hK hK𝒞 V k
  exact ⟨C, hC, fun η a M hη ha hM => ⟨OpenTest.phase h𝒞 V η a, fun x => rfl, h1 η a M hη ha hM⟩⟩

lemma smooth (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f 𝒞) : IsBoundedFactor 𝒞 K fun _ x => f x := fun k => by
  obtain ⟨C, hC, h1⟩ := exists_derivBound_smul (F := ℝ) h𝒞 hK hK𝒞 k hf
  exact ⟨C, hC, fun η a M hη ha hM => ⟨OpenTest.mul h𝒞 hf a, fun x => rfl, fun x hx => by
    rw [OpenTest.mul_apply, ha x hx, mul_zero], h1 a M a.smooth ha hM⟩⟩

end IsBoundedFactor

/-! ## All directions -/

/-- **Decay against waves in all directions.** -/
theorem exists_wave_le_of_fields (h𝒞 : IsOpen 𝒞) (h0 : (0 : EuclideanSpace ℝ ι) ∉ 𝒞)
    (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (V : κ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (c : κ → ℝ)
    (hV : ∀ η x, ∑ v, c v * ⟪η, V v x⟫_ℝ ^ 2 = ‖η‖ ^ 2 * ‖x‖ ^ 2) (N : ℕ) {Λ : Type*}
    {R : Λ → OpenTest 𝒞 →ₗ[ℝ] ℂ} {E : Λ → ℝ → ℝ}
    (h : ∀ v, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ l, ∀ η : EuclideanSpace ℝ ι, ‖η‖ = 1 → ∀ ρ ≥ 0,
      ∀ (θ : ℝ) (b : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, b x = 0) → DerivBound k M b →
        ρ ^ N * ‖R l (((OpenTest.phase h𝒞 (V v) η ^ (2 * N)) b).mulWave (ρ • η) θ)‖ ≤
          C * M * E l ρ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ l, ∀ η : EuclideanSpace ℝ ι, ‖η‖ = 1 → ∀ ρ ≥ 0,
      ∀ (θ : ℝ) (b : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, b x = 0) → DerivBound k M b →
        ρ ^ N * ‖R l (b.mulWave (ρ • η) θ)‖ ≤ C * M * E l ρ := by
  choose k₀ C₀ hC₀ h using h
  -- Every monomial of a high degree contains a high power of one factor.
  set I := Finset.piAntidiag (Finset.univ : Finset κ) (Fintype.card κ * N) with hI
  have h1 : ∀ m ∈ I, ∃ v, N ≤ m v := fun m hm => by
    obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : κ => N)
      (g := m) Finset.univ_nonempty (by
        rw [(Finset.mem_piAntidiag.1 hm).1]
        simp)
    exact ⟨v, hv⟩
  choose! v hv using h1
  -- The other factors.
  set p := 2 * (Fintype.card κ * N) with hp
  have hs : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ ι => (‖x‖ ^ p)⁻¹) 𝒞 := fun x hx => by
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact ((((contDiffAt_norm ℝ hx0).pow p).inv
      (pow_ne_zero _ (norm_ne_zero_iff.2 hx0)))).contDiffWithinAt
  let q : (κ → ℕ) → κ → ℕ := fun m w => 2 * m w - if w = v m then 2 * N else 0
  have h2 : ∀ m, IsBoundedFactor 𝒞 K ((∏ w, (fun η x => ⟪η, V w x⟫_ℝ) ^ q m w) *
      fun _ x => (‖x‖ ^ p)⁻¹) := fun m =>
    (IsBoundedFactor.prod _ fun w => (IsBoundedFactor.phase h𝒞 hK hK𝒞 (V w)).pow _).mul
      (.smooth h𝒞 hK hK𝒞 hs)
  choose B hB h2 using fun m => h2 m (k₀ (v m))
  let g : (κ → ℕ) → ℝ := fun m => Nat.multinomial Finset.univ m * ∏ w, c w ^ m w
  refine ⟨∑ m ∈ I, k₀ (v m), ∑ m ∈ I, |g m| * (C₀ (v m) * B m), Finset.sum_nonneg fun m _ => by
    have := hC₀ (v m); have := hB m; positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
  have h3 : ∀ m ∈ I, ∃ b' : OpenTest 𝒞, (∀ x, b' x = (∏ w, ⟪η, V w x⟫_ℝ ^ q m w) *
      (‖x‖ ^ p)⁻¹ * b x) ∧ (∀ x ∉ K, b' x = 0) ∧ DerivBound (k₀ (v m)) (B m * M) b' :=
    fun m hm => by
      obtain ⟨b', h4, h5⟩ := h2 m η b M hη.le hb (hM.antitone
        (Finset.single_le_sum (f := fun m => k₀ (v m)) (fun _ _ => Nat.zero_le _) hm))
      exact ⟨b', fun x => by rw [h4]; simp [Finset.prod_apply], h5⟩
  choose! b' h4 h5 h6 using h3
  have h7 : b = ∑ m ∈ I, g m • (OpenTest.phase h𝒞 (V (v m)) η ^ (2 * N)) (b' m) := by
    refine OpenTest.ext_of_mem fun x hx => ?_
    have hx0 : ‖x‖ ^ p ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 fun h => h0 (h ▸ hx))
    have h8 : ‖x‖ ^ p = ∑ m ∈ I, g m * ∏ w, ⟪η, V w x⟫_ℝ ^ (2 * m w) := by
      have h9 := hV η x
      rw [hη, one_pow, one_mul] at h9
      rw [hp, pow_mul, ← h9, Finset.sum_pow_eq_sum_piAntidiag]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g, mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_assoc]
    rw [OpenTest.sum_apply]
    calc b x = (∑ m ∈ I, g m * ∏ w, ⟪η, V w x⟫_ℝ ^ (2 * m w)) * (‖x‖ ^ p)⁻¹ * b x := by
          rw [← h8, mul_inv_cancel₀ hx0, one_mul]
      _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [OpenTest.smul_apply, OpenTest.phase_pow_apply, h4 m hm]
        have h9 : ∏ w, ⟪η, V w x⟫_ℝ ^ (2 * m w) =
            ⟪η, V (v m) x⟫_ℝ ^ (2 * N) * ∏ w, ⟪η, V w x⟫_ℝ ^ q m w := by
          have h10 : ⟪η, V (v m) x⟫_ℝ ^ (2 * N) =
              ∏ w, ⟪η, V w x⟫_ℝ ^ (if w = v m then 2 * N else 0) := by
            rw [Finset.prod_eq_single (v m) (fun w _ hw => by rw [ite_eq_right hw, pow_zero])
              fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl]
          rw [h10, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [← pow_add]
          congr 1
          have := hv m hm
          simp only [q]
          split_ifs with h11
          · subst h11
            omega
          · omega
        rw [h9]
        ring
  have h8 : R l (b.mulWave (ρ • η) θ) = ∑ m ∈ I, (g m : ℂ) *
      R l (((OpenTest.phase h𝒞 (V (v m)) η ^ (2 * N)) (b' m)).mulWave (ρ • η) θ) := by
    have h9 : ∀ a : OpenTest 𝒞, a.mulWave (ρ • η) θ =
        OpenTest.mul h𝒞 (contDiff_wave (ρ • η) θ).contDiffOn a := fun a => rfl
    conv_lhs => rw [h7]
    simp only [h9, map_sum, map_smul, Complex.real_smul]
  rw [h8]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h (v m) l η hη ρ hρ θ (b' m) _ (h5 m hm) (h6 m hm))
    (abs_nonneg _)).trans (le_of_eq (by ring))

/-! ## Rotations and dilations -/

/-- The dilations and the rotations in the planes of two coordinates. -/
def coneField : Option {p : ι × ι // p.1 ≠ p.2} → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι
  | none => .id ℝ _
  | some p => rotationGenerator p.1.1 p.1.2

lemma sum_coneField_sq (η x : EuclideanSpace ℝ ι) :
    ∑ v : Option {p : ι × ι // p.1 ≠ p.2}, (if v = none then 1 else 1 / 2) *
      ⟪η, coneField v x⟫_ℝ ^ 2 = ‖η‖ ^ 2 * ‖x‖ ^ 2 := by
  have h1 : ∀ a b, ⟪η, rotationGenerator a b x⟫_ℝ = x a * η b - x b * η a := fun a b => by
    rw [rotationGenerator_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp
  have h2 : ⟪η, x⟫_ℝ = ∑ a, x a * η a := by
    rw [PiLp.inner_apply]
    simp
  rw [Fintype.sum_option]
  simp only [coneField, h1, reduceCtorEq, ite_true, ite_false, ContinuousLinearMap.id_apply]
  have h3 : ∑ p : {p : ι × ι // p.1 ≠ p.2}, 1 / 2 * (x p.1.1 * η p.1.2 - x p.1.2 * η p.1.1) ^ 2 =
      ∑ p : ι × ι, 1 / 2 * (x p.1 * η p.2 - x p.2 * η p.1) ^ 2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : ι × ι => p.1 ≠ p.2) (by simp)
      fun p => 1 / 2 * (x p.1 * η p.2 - x p.2 * η p.1) ^ 2]
    refine Finset.sum_filter_of_ne fun p _ hp h => hp ?_
    rw [h, sub_self, zero_pow two_ne_zero, mul_zero]
  have h4 : ∑ a, ∑ b, 1 / 2 * (x a * η b - x b * η a) ^ 2 = 1 / 2 * ((∑ a, x a ^ 2) *
      (∑ b, η b ^ 2)) + 1 / 2 * ((∑ a, η a ^ 2) * (∑ b, x b ^ 2)) -
        (∑ a, x a * η a) * (∑ b, x b * η b) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h3, Fintype.sum_prod_type, h4, h2, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  ring

end MolecularGround
