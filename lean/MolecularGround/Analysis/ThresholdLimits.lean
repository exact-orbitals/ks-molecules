module

public import MolecularGround.Analysis.MomentSize
public import MolecularGround.Analysis.NearLinear

/-!
# The limits at the threshold

If the moments of `u` of an order below `N` have no homogeneous part, then the moments of the order
`N` have one, the limit of `κ^{2(i+j+k+1)} I_{ijk0}` (`exists_threshold_limit`). For a chain
`u₀, u₁, …` with `h u_n = u_{n+1}` near the nucleus this limit is bounded by the norms of finitely
many `u_n` in `L²` (`exists_chain_bound`).
-/

open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- The moments of `u` of an order below `N` have no homogeneous part at infinity. -/
def VanishesBelow (𝓕 : Frame) (r : ℝ) (N : ℕ → ℕ) (u : R3 → ℂ) : Prop :=
  ∀ i j k : ℕ, 2 * j + k < N k →
    Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r u i j k 0 κ) atTop (𝓝 0)

variable {𝓕 : Frame} {r : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {P : Type*} {κc A A' : P → ℝ}
  {u F : P → R3 → ℂ} {N : ℕ → ℕ} {L : ℤ} {Z : ℝ}

lemma VanishesBelow.congr {u u' : R3 → ℂ} (hr : 0 < r) (h : VanishesBelow 𝓕 r N u)
    (hu : ∀ᵐ y, ‖y‖ ≤ r → u y = u' y) : VanishesBelow 𝓕 r N u' := fun i j k hN => by
  rw [← moment_congr hr hu]; exact h i j k hN

lemma VanishesBelow.add_mul {u u' : R3 → ℂ} (hr : 0 < r) (h : VanishesBelow 𝓕 r N u)
    (h' : VanishesBelow 𝓕 r N u') (hu : MemLp u 2 volume) (hu' : MemLp u' 2 volume) (c : ℂ) :
    VanishesBelow 𝓕 r N fun y => u y + c * u' y := fun i j k hN => by
  have h1 := (h i j k hN).add ((h' i j k hN).const_mul c)
  rw [mul_zero, add_zero] at h1
  refine h1.congr fun κ => ?_
  rw [moment_add_mul hr hu hu', smul_add, mul_smul_comm]

lemma vanishesBelow_zero : VanishesBelow 𝓕 r N fun _ => 0 := fun i j k _ => by
  simp [moment, laplaceIntegral]

lemma VanishesBelow.const_mul {u : R3 → ℂ} (h : VanishesBelow 𝓕 r N u) (c : ℂ) :
    VanishesBelow 𝓕 r N fun y => c * u y := fun i j k hN => by
  have h1 := (h i j k hN).const_mul c
  rw [mul_zero] at h1
  refine h1.congr fun κ => ?_
  rw [moment_const_mul, mul_smul_comm]

lemma VanishesBelow.sum {ι : Type*} (s : Finset ι) (hr : 0 < r) {u : ι → R3 → ℂ}
    (h : ∀ i, VanishesBelow 𝓕 r N (u i)) (hu : ∀ i, MemLp (u i) 2 volume) (c : ι → ℂ) :
    VanishesBelow 𝓕 r N fun y => ∑ i ∈ s, c i * u i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesBelow_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_comm (c i * _)]
    exact ih.add_mul hr (h i) (memLp_finsetSum _ fun j _ => (hu j).const_mul _) (hu i) (c i)

lemma IsSmall.mul_weight {θ E : ℝ} {f : P → ℝ → ℂ} (h : IsSmall κc A θ E f) {g : P → ℝ}
    (hg : ∀ p, 0 ≤ g p) : IsSmall κc (fun p => g p * A p) θ E fun p κ => (g p : ℂ) * f p κ := by
  obtain ⟨κ₀, C, h1, hC, h⟩ := h
  refine ⟨κ₀, C, h1, hC, fun p hp κ hκ => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg p)]
  exact (mul_le_mul_of_nonneg_left (h p hp κ hκ) (hg p)).trans (le_of_eq (by ring))

/-- **The limit at the threshold.** -/
theorem exists_threshold_limit (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hsol : ∀ p, SolvesNear Z V r (u p) (F p)) (hκ : ∀ p, 0 < κc p)
    (hu : ∀ p, MemLp (u p) 2 volume)
    (hF : ∀ p, IntegrableOn (F p) (Metric.closedBall 0 r) volume) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, 1 ≤ κc p → l2Norm (u p) ≤ κc p * A p)
    (h : ∀ i j k q, IsSmall κc A (momentTier N j k q) (momentSize N L i j k q)
      fun p => moment 𝓕 r (u p) i j k q) {i j k : ℕ}
    (hS : IsSmall κc A (-(1 / 4)) (naturalSize N i k 0 - 1)
      fun p κ => moment 𝓕 r (F p) i j k 1 κ + κc p ^ 2 / 2 * moment 𝓕 r (u p) i j k 1 κ)
    (hX : 2 * j + k = N k) (hL : (2 + i + N k : ℤ) ≤ L) :
    ∃ κ₁ C : ℝ, 1 ≤ κ₁ ∧ 0 ≤ C ∧ ∀ p, κ₁ ≤ κc p → ∃ T : ℂ,
      Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r (u p) i j k 0 κ) atTop
        (𝓝 T) ∧ ‖T‖ ≤ C * A p := by
  obtain ⟨B, hB⟩ := hV.bounded
  have hsys := isMomentSystem_moment (𝓕 := 𝓕) hsol hV.pos hV.measurable hB hu hF hκ
  have hE : momentSize N L i j k 0 = naturalSize N i k 0 := momentSize_eq_naturalSize hL
  have hγ : naturalSize N i k 0 = 2 * ((i : ℝ) + j + k + 1) := by
    have : (N k : ℝ) = 2 * j + k := by exact_mod_cast hX.symm
    rw [naturalSize, this]; push_cast; ring
  have hP : IsSmall κc A (-(1 / 4)) (naturalSize N i k 0 - 1)
      fun p => moment 𝓕 r (fun y => V y * u p y) i j k 1 := by
    refine (isSmall_potential hV hN hu hA0 hA h i j k 1).mono hA0 ?_ ?_ <;>
    · have h1 := momentSize_succ N L i j k 0
      rw [hE, zero_add] at h1
      linarith
  have hC := isSmall_cutoffError (𝓕 := 𝓕) hV.pos hu hA0 hA i j k 0 (θ := -(1 / 4)) le_rfl
    (naturalSize N i k 0 - 1)
  have hW : IsSmall κc A (-(1 / 4)) (naturalSize N i k 0 - 1) fun p κ =>
      (0 * (i + j + k + 1 + (0 - 1) / 2) : ℂ) * moment 𝓕 r (u p) i j k (0 - 1) κ +
      ((2 * i * j : ℂ) * moment 𝓕 r (u p) (i - 1) (j - 1) k (0 + 1) κ +
      ((k * (k - 1) / 2 : ℂ) * moment 𝓕 r (u p) i j (k - 2) (0 + 1) κ +
        momentSource 𝓕 r V (κc p) (u p) (F p) i j k 0 κ)) := by
    refine IsSmall.add (by simpa using IsSmall.zero) (IsSmall.add ?_ (IsSmall.add ?_ ?_))
    · rcases i with _ | i
      · simpa using IsSmall.zero
      rcases j with _ | j
      · simpa using IsSmall.zero
      refine ((h i j k 1).mono hA0 ?_ ?_).const_mul _ <;>
        rw [← hE, momentSize_lower]
      have : momentTier N j k 1 = -(1 / 4) := ite_eq_left (by omega)
      rw [this]; simp
    · rcases k with _ | _ | k
      · simpa using IsSmall.zero
      · simpa using IsSmall.zero
      refine ((h i j k 1).mono hA0 ?_ ?_).const_mul _ <;>
        rw [← hE, momentSize_lower' hN.period]
      have : momentTier N j k 1 = -(1 / 4) := ite_eq_left (by
        have h2 : N (k + 1 + 1) = N k := hN.period k
        omega)
      rw [this]; simp
    · refine ((hS.add hP).add hC).congr (κ₀ := 0) fun p _ κ _ => ?_
      rw [momentSource]
      ring
  have h0 : (0 : ℝ) ≤ i + j + k := by positivity
  obtain ⟨κ₁, C, h1, hC, hT⟩ := IsSmall.exists_limit (γ := (i : ℝ) + j + k + 1) (Z := Z)
    (κ₀ := 1) (y := fun p => moment 𝓕 r (u p) i j k 0) (by linarith) (fun p _ =>
      ⟨fun κ hκ => (hsys.hasDerivAt p i j k 0 κ hκ).differentiableAt, fun κ hκ => by
        rw [(hsys.hasDerivAt p i j k 0 κ hκ).deriv]
        simpa only [Nat.cast_zero, add_zero] using hsys.eq p i j k 0 κ hκ⟩) hW
    (by rw [hγ]; linarith)
  refine ⟨κ₁, C, h1, hC, fun p hp => ?_⟩
  obtain ⟨T, hT1, hT2⟩ := hT p hp
  refine ⟨T, hT1, hT2.trans (le_of_eq ?_)⟩
  rw [hγ, sub_self, Real.rpow_zero, mul_one]

/-- The size of the moments along a chain. Each step of the chain costs `κ_c²`. -/
theorem isSmall_chain (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) {M : ℕ}
    {u : P → ℕ → R3 → ℂ} (hκ : ∀ p, 0 < κc p) (hu : ∀ p, ∀ n ≤ M, MemLp (u p n) 2 volume)
    (hsol : ∀ p, ∀ n < M, SolvesNear Z V r (u p n) (u p (n + 1)))
    (hT : ∀ p, ∀ n ≤ M, VanishesBelow 𝓕 r N (u p n)) (hA0 : ∀ p, 0 ≤ A p)
    (hA : ∀ p, ∀ n ≤ M, l2Norm (u p n) ≤ A p) (l : ℕ) : ∀ n, n + l ≤ M → ∀ i j k q,
      IsSmall κc (fun p => (κc p ^ 2) ^ l * A p) (momentTier N j k q)
        (momentSize N ((l : ℤ) - 2) i j k q) fun p => moment 𝓕 r (u p n) i j k q := by
  have hA' : ∀ (l : ℕ) p, 1 ≤ κc p → A p ≤ κc p * ((κc p ^ 2) ^ l * A p) := fun l p hp => by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hA0 p) (one_le_mul_of_one_le_of_one_le hp
      (one_le_pow₀ (one_le_pow₀ hp)))
  induction l with
  | zero =>
    intro n hn i j k q
    simpa using isSmall_crude (fun p => hu p n (by omega)) hA0 (fun p hp =>
      (hA p n (by omega)).trans (by simpa using hA' 0 p hp)) i j k q
  | succ l ih =>
    intro n hn i j k q
    have h1 : (((l + 1 : ℕ) : ℤ) - 2) = ((l : ℤ) - 2) + 1 := by push_cast; ring
    have hw : ∀ p, 1 ≤ κc p → (κc p ^ 2) ^ l * A p ≤ (κc p ^ 2) ^ (l + 1) * A p := fun p hp =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hp) l.le_succ) (hA0 p)
    have hA1 : ∀ p, 0 ≤ (κc p ^ 2) ^ (l + 1) * A p := fun p => mul_nonneg (by positivity) (hA0 p)
    rw [h1]
    refine isSmall_step hV hN (fun p => hsol p n (by omega)) hκ (fun p => hu p n (by omega))
      (fun p => integrableOn_ball (hu p (n + 1) (by omega))) hA1 (fun p hp =>
        (hA p n (by omega)).trans (hA' (l + 1) p hp))
      (fun i j k q => (ih n (by omega) i j k q).mono_weight hw)
      (fun i j k q => ?_) (fun i j k h2 _ => ⟨0, fun p _ => hT p n (by omega) i j k h2⟩) i j k q
    have h2 := (ih (n + 1) (by omega) i j k (q + 1)).mono_weight hw
    have h3 := ((ih n (by omega) i j k (q + 1)).mul_weight (g := fun p => κc p ^ 2 / 2)
      fun p => by positivity).mono_weight (A' := fun p => (κc p ^ 2) ^ (l + 1) * A p) fun p _ => by
        rw [pow_succ (κc p ^ 2) l]
        have : 0 ≤ (κc p ^ 2) ^ l * κc p ^ 2 * A p := mul_nonneg (by positivity) (hA0 p)
        linarith
    refine (((h2.add h3).mono hA1 le_rfl ?_).source_of hA1).congr (κ₀ := 0) fun p _ κ _ => ?_
    · linarith [momentTier_le_quarter (N := N) j k (q + 1)]
    · push_cast; ring

/-- **The limit at the threshold is continuous along chains.** -/
theorem exists_chain_bound (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) {i j k M : ℕ}
    (hX : 2 * j + k = N k) (hM : i + N k + 5 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℕ → R3 → ℂ,
      (∀ n ≤ M, MemLp (u n) 2 volume) → (∀ n < M, SolvesNear Z V r (u n) (u (n + 1))) →
      (∀ n ≤ M, VanishesBelow 𝓕 r N (u n)) → ∃ T : ℂ,
        Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r (u 0) i j k 0 κ) atTop
          (𝓝 T) ∧ ‖T‖ ≤ C * ∑ n ∈ Finset.range (M + 1), l2Norm (u n) := by
  let P := {x : (ℕ → R3 → ℂ) × ℝ // ((∀ n ≤ M, MemLp (x.1 n) 2 volume) ∧
    (∀ n < M, SolvesNear Z V r (x.1 n) (x.1 (n + 1))) ∧
    ∀ n ≤ M, VanishesBelow 𝓕 r N (x.1 n)) ∧ 0 < x.2}
  let A : P → ℝ := fun p => ∑ n ∈ Finset.range (M + 1), l2Norm (p.1.1 n)
  have hA0 : ∀ p, 0 ≤ A p := fun p => Finset.sum_nonneg fun n _ => l2Norm_nonneg _
  have hA : ∀ p : P, ∀ n ≤ M, l2Norm (p.1.1 n) ≤ A p := fun p n hn =>
    Finset.single_le_sum (f := fun n => l2Norm (p.1.1 n)) (fun n _ => l2Norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  set l := i + N k + 4 with hl
  have h := isSmall_chain (P := P) (κc := fun p => p.1.2) (A := A) (u := fun p => p.1.1) hV hN
    (fun p => p.2.2) (fun p => p.2.1.1) (fun p => p.2.1.2.1) (fun p => p.2.1.2.2) hA0 hA l
  have hA1 : ∀ p : P, 0 ≤ (p.1.2 ^ 2) ^ (l + 1) * A p := fun p =>
    mul_nonneg (by positivity) (hA0 p)
  have hw : ∀ p : P, 1 ≤ p.1.2 → (p.1.2 ^ 2) ^ l * A p ≤ (p.1.2 ^ 2) ^ (l + 1) * A p :=
    fun p hp => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hp) l.le_succ) (hA0 p)
  have hL : (2 + i + N k : ℤ) ≤ (l : ℤ) - 2 := by rw [hl]; push_cast; linarith
  have hE : momentSize N ((l : ℤ) - 2) i j k 1 = naturalSize N i k 0 + 1 := by
    rw [← momentSize_eq_naturalSize (j := j) hL]
    linarith [momentSize_succ N ((l : ℤ) - 2) i j k 0]
  have hu0 : ∀ p : P, 1 ≤ p.1.2 → l2Norm (p.1.1 0) ≤ p.1.2 * ((p.1.2 ^ 2) ^ (l + 1) * A p) := by
    intro p hp
    refine (hA p 0 (by omega)).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hA0 p) (one_le_mul_of_one_le_of_one_le hp
      (one_le_pow₀ (one_le_pow₀ hp)))
  have hS : IsSmall (fun p : P => p.1.2) (fun p => (p.1.2 ^ 2) ^ (l + 1) * A p) (-(1 / 4))
      (naturalSize N i k 0 - 1) fun p κ => moment 𝓕 r (p.1.1 1) i j k 1 κ +
        p.1.2 ^ 2 / 2 * moment 𝓕 r (p.1.1 0) i j k 1 κ := by
    have h2 := (h 1 (by omega) i j k 1).mono_weight hw
    have h3 := ((h 0 (by omega) i j k 1).mul_weight (g := fun p => p.1.2 ^ 2 / 2)
      fun p => by positivity).mono_weight (A' := fun p => (p.1.2 ^ 2) ^ (l + 1) * A p)
        fun p _ => by
          rw [pow_succ (p.1.2 ^ 2) l]
          have : 0 ≤ (p.1.2 ^ 2) ^ l * p.1.2 ^ 2 * A p := mul_nonneg (by positivity) (hA0 p)
          linarith
    refine ((h2.add h3).mono hA1 ?_ ?_).congr (κ₀ := 0) fun p _ κ _ => ?_
    · rw [hE]; linarith
    · rw [hE]; linarith [momentTier_le_quarter (N := N) j k 1]
    · push_cast; ring
  obtain ⟨κ₁, C, h1, hC, hlim⟩ := exists_threshold_limit (P := P) (κc := fun p => p.1.2)
    (u := fun p => p.1.1 0) (F := fun p => p.1.1 1) (A := fun p => (p.1.2 ^ 2) ^ (l + 1) * A p)
    (i := i) (j := j) (k := k) hV hN (fun p => p.2.1.2.1 0 (by omega)) (fun p => p.2.2)
    (fun p => p.2.1.1 0 (by omega)) (fun p => integrableOn_ball (p.2.1.1 1 (by omega))) hA1 hu0
    (fun i j k q => (h 0 (by omega) i j k q).mono_weight hw) hS hX hL
  refine ⟨C * (κ₁ ^ 2) ^ (l + 1), by positivity, fun u hu hsol hT => ?_⟩
  obtain ⟨T, h2, h3⟩ := hlim ⟨(u, κ₁), ⟨hu, hsol, hT⟩, by simp; linarith⟩ le_rfl
  exact ⟨T, h2, h3.trans (le_of_eq (mul_assoc _ _ _).symm)⟩

/-- The size of the moments of one function in a chain that does not end. -/
theorem moment_isBigO (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) {b : ℝ}
    {G : R3 → ℂ} (hG : MemLp G 2 volume) (hsol : SolvesNear Z V r G fun y => b * G y)
    (hT : VanishesBelow 𝓕 r N G) (i j k q : ℕ) :
    moment 𝓕 r G i j k q =O[atTop] fun κ : ℝ => κ ^ (-(naturalSize N i k q - 1 / 4)) := by
  obtain ⟨B, hB⟩ := hV.bounded
  set l := i + N k + 4 with hl
  have hL : (2 + i + N k : ℤ) ≤ (l : ℤ) - 2 := by rw [hl]; push_cast; linarith
  let u : {κ : ℝ // 0 < κ} → ℕ → R3 → ℂ := fun _ n y => (b : ℂ) ^ n * G y
  let S : ℝ := ∑ n ∈ Finset.range (l + 1), l2Norm fun y => (b : ℂ) ^ n * G y
  have hu : ∀ p, ∀ n, MemLp (u p n) 2 volume := fun p n => hG.const_mul _
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => l2Norm_nonneg _
  obtain ⟨κ₀, C, h1, hC, h⟩ := isSmall_chain (κc := Subtype.val) (A := fun _ => S) (u := u) (M := l)
    hV hN (fun p => p.2) (fun p n _ => hu p n) (fun p n _ => by
      refine (hsol.const_mul hV.pos hV.measurable hB hG (hG.const_mul _) ((b : ℂ) ^ n)).congr
        (ae_of_all _ fun y _ => rfl) (ae_of_all _ fun y _ => ?_)
      simp only [u, pow_succ]; ring) (fun p n _ => hT.const_mul _) (fun _ => hS)
    (fun p n hn => Finset.single_le_sum (f := fun n => l2Norm fun y => (b : ℂ) ^ n * G y)
      (fun n _ => l2Norm_nonneg _) (Finset.mem_range.2 (by omega))) l 0 (by omega) i j k q
  have h0 : 0 < κ₀ := by linarith
  refine IsBigO.of_bound (C * ((κ₀ ^ 2) ^ l * S)) ?_
  filter_upwards [eventually_ge_atTop κ₀] with κ hκ
  have hκ0 : 0 < κ := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hκ0.le _)]
  have h2 := h ⟨κ₀, h0⟩ le_rfl κ hκ
  simp only [u, pow_zero, one_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [momentSize_eq_naturalSize hL]
  calc _ ≤ (κ / κ₀) ^ (1 / 4 : ℝ) * κ ^ (-naturalSize N i k q) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_div h0).2 hκ) (momentTier_le_quarter _ _ _)
    _ ≤ κ ^ (1 / 4 : ℝ) * κ ^ (-naturalSize N i k q) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Real.rpow_le_rpow (by positivity) (div_le_self hκ0.le h1) (by norm_num)
    _ = _ := by rw [← Real.rpow_add hκ0]; ring_nf

/-- The terms with derivatives of the cutoff decay faster than every power. -/
lemma cutoffError_isBigO (hr : 0 < r) {G : R3 → ℂ} (hG : MemLp G 2 volume) (i j k q : ℕ) (E : ℝ) :
    cutoffError 𝓕 r G i j k q =O[atTop] fun κ : ℝ => κ ^ (-E) := by
  obtain ⟨κ₀, C, h1, hC, h⟩ := isSmall_cutoffError (𝓕 := 𝓕) (P := {κ : ℝ // 0 < κ})
    (κc := Subtype.val) (A := fun _ => l2Norm G) hr (fun _ => hG) (fun _ => l2Norm_nonneg G)
    (fun p hp => le_mul_of_one_le_left (l2Norm_nonneg G) hp) i j k q (θ := 0) (by norm_num) E
  refine IsBigO.of_bound (C * l2Norm G) ?_
  filter_upwards [eventually_ge_atTop κ₀] with κ hκ
  have hκ0 : 0 < κ := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hκ0.le _)]
  simpa using h ⟨κ₀, by linarith⟩ le_rfl κ hκ

end MolecularGround
