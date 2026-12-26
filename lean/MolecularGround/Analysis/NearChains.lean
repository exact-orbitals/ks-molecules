module

public import MolecularGround.Analysis.ThresholdLimits

/-!
# Chains near a nucleus

A chain is a finite sequence `u₀, …, u_M` with `h u_n = u_{n+1}` near the nucleus, where all moments
of an order below `N` have no homogeneous part. The chains form a linear space. A linear combination
of limits at the threshold is bounded on chains by the norm (`exists_limitSum_bound`), so it is zero
on every chain that is a limit in `L²` of chains on which it is zero (`limitSum_tendsto_zero`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- `u₀, …, u_M` with `h u_n = u_{n+1}` near the nucleus, without moments of an order below `N`. -/
structure IsNearChain (𝓕 : Frame) (r Z : ℝ) (V : R3 → ℝ) (N : ℕ → ℕ) (M : ℕ) (u : ℕ → R3 → ℂ) :
    Prop where
  memLp : ∀ n ≤ M, MemLp (u n) 2 volume
  solves : ∀ n < M, SolvesNear Z V r (u n) (u (n + 1))
  vanishes : ∀ n ≤ M, VanishesBelow 𝓕 r N (u n)

/-- A linear combination of the quantities whose limits are the homogeneous parts of moments. -/
def limitSum (𝓕 : Frame) (r : ℝ) (s : Finset (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ → ℂ) (u : R3 → ℂ)
    (κ : ℝ) : ℂ :=
  ∑ x ∈ s, a x * (κ ^ (2 * ((x.1 : ℝ) + x.2.1 + x.2.2 + 1)) • moment 𝓕 r u x.1 x.2.1 x.2.2 0 κ)

variable {𝓕 : Frame} {r Z : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {M : ℕ}
  {u u' : ℕ → R3 → ℂ} {s : Finset (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ → ℂ}

lemma IsNearChain.congr (hr : 0 < r) (h : IsNearChain 𝓕 r Z V N M u)
    (hu : ∀ n ≤ M, ∀ᵐ y, ‖y‖ ≤ r → u n y = u' n y) (hu' : ∀ n ≤ M, MemLp (u' n) 2 volume) :
    IsNearChain 𝓕 r Z V N M u' :=
  ⟨hu', fun n hn => (h.solves n hn).congr (hu n hn.le) (hu (n + 1) hn),
    fun n hn => (h.vanishes n hn).congr hr (hu n hn)⟩

lemma IsNearChain.add_mul (hV : HasMonomialExpansion 𝓕 r V v) (h : IsNearChain 𝓕 r Z V N M u)
    (h' : IsNearChain 𝓕 r Z V N M u') (c : ℂ) :
    IsNearChain 𝓕 r Z V N M fun n y => u n y + c * u' n y := by
  obtain ⟨B, hB⟩ := hV.bounded
  exact ⟨fun n hn => (h.memLp n hn).add ((h'.memLp n hn).const_mul c), fun n hn =>
    SolvesNear.add_smul hV.pos hV.measurable hB (h.solves n hn) (h'.solves n hn)
      (h.memLp n hn.le) (h'.memLp n hn.le) (integrableOn_ball (h.memLp _ hn))
      (integrableOn_ball (h'.memLp _ hn)) c,
    fun n hn => (h.vanishes n hn).add_mul hV.pos (h'.vanishes n hn) (h.memLp n hn)
      (h'.memLp n hn) c⟩

lemma isNearChain_zero : IsNearChain 𝓕 r Z V N M fun _ _ => 0 :=
  ⟨fun _ _ => MemLp.zero', fun _ _ => solvesNear_zero, fun _ _ => vanishesBelow_zero⟩

lemma limitSum_singleton (i j k : ℕ) (u : R3 → ℂ) :
    limitSum 𝓕 r {(i, j, k)} (fun _ => 1) u =
      fun κ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r u i j k 0 κ := by
  funext κ
  simp only [limitSum, Finset.sum_singleton, one_mul]

lemma limitSum_congr {u u' : R3 → ℂ} (hr : 0 < r) (hu : ∀ᵐ y, ‖y‖ ≤ r → u y = u' y) :
    limitSum 𝓕 r s a u = limitSum 𝓕 r s a u' := by
  funext κ
  simp only [limitSum, moment_congr hr hu]

lemma limitSum_add_mul {u u' : R3 → ℂ} (hr : 0 < r) (hu : MemLp u 2 volume)
    (hu' : MemLp u' 2 volume) (c : ℂ) (κ : ℝ) : limitSum 𝓕 r s a (fun y => u y + c * u' y) κ =
      limitSum 𝓕 r s a u κ + c * limitSum 𝓕 r s a u' κ := by
  simp only [limitSum, moment_add_mul hr hu hu', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.real_smul]
  ring

lemma limitSum_const_mul {u : R3 → ℂ} (c : ℂ) (κ : ℝ) :
    limitSum 𝓕 r s a (fun y => c * u y) κ = c * limitSum 𝓕 r s a u κ := by
  simp only [limitSum, moment_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.real_smul]
  ring

lemma limitSum_zero (κ : ℝ) : limitSum 𝓕 r s a (fun _ => 0) κ = 0 := by
  simp [limitSum, moment, laplaceIntegral]

lemma limitSum_sum {ι : Type*} [Fintype ι] (hr : 0 < r) {u : ι → R3 → ℂ}
    (hu : ∀ i, MemLp (u i) 2 volume) (c : ι → ℂ) (κ : ℝ) :
    limitSum 𝓕 r s a (fun y => ∑ i, c i * u i y) κ = ∑ i, c i * limitSum 𝓕 r s a (u i) κ := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using limitSum_zero κ
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi, add_comm (c i * _)]
    rw [limitSum_add_mul hr (memLp_finsetSum _ fun j _ => (hu j).const_mul _) (hu i), ih]

/-- **Limits at the threshold are bounded on chains.** -/
theorem exists_limitSum_bound (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) (a : ℕ × ℕ × ℕ → ℂ)
    (hM : ∀ x ∈ s, x.1 + N x.2.2 + 5 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, IsNearChain 𝓕 r Z V N M u → ∃ T : ℂ,
      Tendsto (limitSum 𝓕 r s a (u 0)) atTop (𝓝 T) ∧
        ‖T‖ ≤ C * ∑ n ∈ Finset.range (M + 1), l2Norm (u n) := by
  choose! C hC h using fun x (hx : x ∈ s) =>
    exists_chain_bound (Z := Z) (i := x.1) hV hN (hs x hx) (hM x hx)
  refine ⟨∑ x ∈ s, ‖a x‖ * C x, Finset.sum_nonneg fun x hx => mul_nonneg (norm_nonneg _) (hC x hx),
    fun u hu => ?_⟩
  choose! T hT hTn using fun x (hx : x ∈ s) => h x hx u hu.memLp hu.solves hu.vanishes
  refine ⟨∑ x ∈ s, a x * T x, tendsto_finsetSum _ fun x hx => (hT x hx).const_mul (a x), ?_⟩
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun x hx => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hTn x hx) (norm_nonneg _)

/-- A limit in `L²` of chains with vanishing limits. -/
theorem limitSum_tendsto_zero (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) (hM : ∀ x ∈ s, x.1 + N x.2.2 + 5 ≤ M)
    (hu : IsNearChain 𝓕 r Z V N M u)
    (h : ∀ ε > 0, ∃ u', IsNearChain 𝓕 r Z V N M u' ∧
      Tendsto (limitSum 𝓕 r s a (u' 0)) atTop (𝓝 0) ∧
      ∀ n ≤ M, l2Norm (fun y => u n y + (-1) * u' n y) ≤ ε) :
    Tendsto (limitSum 𝓕 r s a (u 0)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_limitSum_bound (Z := Z) hV hN hs a hM
  obtain ⟨T, hT, -⟩ := hb u hu
  suffices h0 : T = 0 by rwa [h0] at hT
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  obtain ⟨u', h1, h2, h3⟩ := h (δ / (C * (M + 1) + 1)) (by positivity)
  obtain ⟨T', hT', hn⟩ := hb _ (hu.add_mul hV h1 (-1))
  have h4 : T' = T := by
    refine tendsto_nhds_unique hT' ?_
    have h5 := hT.add (h2.const_mul (-1))
    rw [mul_zero, add_zero] at h5
    exact h5.congr fun κ => (limitSum_add_mul hV.pos (hu.memLp 0 (Nat.zero_le _))
      (h1.memLp 0 (Nat.zero_le _)) (-1) κ).symm
  rw [h4] at hn
  rw [zero_add]
  calc ‖T‖ ≤ C * ∑ n ∈ Finset.range (M + 1), δ / (C * (M + 1) + 1) := by
        refine hn.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) hC)
        exact h3 n (by simpa [Nat.lt_succ_iff] using hn)
    _ = C * (M + 1) / (C * (M + 1) + 1) * δ := by simp; ring
    _ ≤ 1 * δ := by
        refine mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) hδ.le
    _ = δ := one_mul δ

end MolecularGround
