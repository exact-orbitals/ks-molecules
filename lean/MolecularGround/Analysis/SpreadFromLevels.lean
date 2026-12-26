module

public import MolecularGround.Analysis.NearChains
public import MolecularGround.Analysis.ShiftedFamily
public import MolecularGround.Analysis.DecayingFunctions
public import MolecularGround.Analysis.OneElectronSpectral
public import MolecularGround.Analysis.LevelDerivative

/-!
# From the levels to the resolvent

Let `W_c` solve `(h + c) W_c = D`. The parts of `D` on the levels are assumed to have no homogeneous
part of some kind at the nucleus. Then the same holds for `W_c`. A linear combination of finitely
many `W_c` starts a chain `u₀, …, u_M` with `h u_n = u_{n+1}`. By the continuum lemma it is a limit
in `L²` near the nucleus of chains from the levels, and on chains the homogeneous parts depend
continuously on the norm in `L²`.
-/

open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- A finite family in `L²` that is orthogonal to everything that is orthogonal to a linear space
of families is a limit of families in the space. -/
theorem exists_approx_of_orthogonal {n : ℕ} (K : Submodule ℂ (Fin n → R3 → ℂ))
    (hK : ∀ w ∈ K, ∀ i, MemLp (w i) 2 volume) {U : Fin n → R3 → ℂ}
    (hU : ∀ i, MemLp (U i) 2 volume)
    (h : ∀ g : Fin n → R3 → ℂ, (∀ i, MemLp (g i) 2 volume) →
      (∀ w ∈ K, ∑ i, ∫ y, inner ℂ (g i y) (w i y) = 0) →
      ∑ i, ∫ y, inner ℂ (g i y) (U i y) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K, ∀ i, l2Norm (fun y => U i y + (-1) * w i y) ≤ ε := by
  let H := PiLp 2 fun _ : Fin n => Lp ℂ 2 (volume : Measure R3)
  let J : K →ₗ[ℂ] H :=
    { toFun := fun w => WithLp.toLp 2 fun i => (hK w.1 w.2 i).toLp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let x : H := WithLp.toLp 2 fun i => (hU i).toLp
  have hin : ∀ (g : H) (w : Fin n → R3 → ℂ) (hw : ∀ i, MemLp (w i) 2 volume),
      inner ℂ g (WithLp.toLp 2 fun i => (hw i).toLp) = ∑ i, ∫ y, inner ℂ (g i y) (w i y) :=
    fun g w hw => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => inner_eq_integral_of_ae .rfl (hw i).coeFn_toLp
  have hx : x ∈ (LinearMap.range J).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro g hg
    refine (hin g U hU).trans (h _ (fun i => Lp.memLp (g i)) fun w hw => ?_)
    rw [← hin g w (hK w hw)]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self J ⟨w, hw⟩) hg
  obtain ⟨z, ⟨w, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 hx ε hε
  refine ⟨w.1, w.2, fun i => ?_⟩
  have h1 : ‖(x - J w) i‖ ≤ ε :=
    (PiLp.norm_apply_le _ i).trans (by rw [← dist_eq_norm]; exact hz.le)
  have h2 : (x - J w) i = ((hU i).add ((hK w.1 w.2 i).const_mul (-1))).toLp
      (fun y => U i y + (-1) * w.1 i y) := by
    change (hU i).toLp - (hK w.1 w.2 i).toLp = _
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by simp [sub_eq_add_neg])
  rw [h2, Lp.norm_toLp] at h1
  exact h1

variable {mol : Molecule} {𝓕 : Frame} {r Z : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ}
  {M : ℕ} {s : Finset (ℕ × ℕ × ℕ)} {a : ℕ × ℕ × ℕ → ℂ} {D u : R3 → ℂ}

/-- The equation at another energy. -/
lemma IsWeakSolution.shift {L : ℂ} (h : IsWeakSolution mol L u D) (L' : ℂ) :
    IsWeakSolution mol L' u fun y => D y - (L' - L) * u y := fun η hη =>
  (h η hη).trans (integral_congr_ae (ae_of_all _ fun y => by
    simp only [Complex.real_smul, smul_eq_mul]; ring))

/-- The equation near the nucleus at the origin. -/
lemma IsWeakSolution.solvesNear {L : ℂ} (h : IsWeakSolution mol L u D)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y) :
    SolvesNear Z V r u fun y => D y + L * u y := fun η hη h0 => by
  refine Eq.trans (integral_congr_ae ?_) (h η hη)
  filter_upwards [ae_ne_zero] with y hy
  rcases lt_or_ge r ‖y‖ with h1 | h1
  · rw [Molecule.oneElectron, laplacian_eq_zero_of_notMem h0 h1, h0 y h1.le]; simp
  · rw [Molecule.oneElectron, hpot y h1 hy]

/-- The part of a solution of `(h + c) W = D` on a level. -/
lemma IsWeakSolution.integral_inner {b c : ℝ} {W w : R3 → ℂ}
    (h : IsWeakSolution mol (-c : ℝ) W D) (hW : MemLp W 2 volume) (hD : MemLp D 2 volume)
    (hw : IsInLevel mol b w) :
    ((b : ℂ) + c) * ∫ y, inner ℂ (w y) (W y) = ∫ y, inner ℂ (w y) (D y) := by
  have h1 := (h.shift b).orthogonal hW (hD.sub (hW.const_mul _)) hw
  have h2 : ∀ y, inner ℂ (w y) (D y - ((b : ℂ) - (-c : ℝ)) * W y) =
      inner ℂ (w y) (D y) - ((b : ℂ) + c) * inner ℂ (w y) (W y) := fun y => by
    rw [inner_sub_right, ← smul_eq_mul, inner_smul_right]
    push_cast
    ring
  replace h1 := (integral_congr_ae (ae_of_all _ fun y => (h2 y).symm)).trans h1
  rw [integral_sub (integrable_inner hw.memLp hD) ((integrable_inner hw.memLp hW).const_mul _),
    integral_const_mul, sub_eq_zero] at h1
  exact h1.symm

/-- The chains on which a linear combination of limits is zero. -/
def zeroChains (a : ℕ × ℕ × ℕ → ℂ) (s : Finset (ℕ × ℕ × ℕ)) (Z : ℝ) (N : ℕ → ℕ) (M : ℕ)
    (hV : HasMonomialExpansion 𝓕 r V v) : Submodule ℂ (Fin (M + 1) → R3 → ℂ) where
  carrier := {w | IsNearChain 𝓕 r Z V N M (fun k => w (Fin.ofNat (M + 1) k)) ∧
    Tendsto (limitSum 𝓕 r s a (w (Fin.ofNat (M + 1) 0))) atTop (𝓝 0)}
  zero_mem' := ⟨isNearChain_zero, tendsto_const_nhds.congr fun κ => (limitSum_zero κ).symm⟩
  add_mem' := by
    rintro w w' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨?_, ?_⟩
    · have h3 := h1.add_mul hV h1' 1
      simp only [one_mul] at h3
      exact h3
    · have h3 := h2.add (h2'.const_mul 1)
      rw [mul_zero, add_zero] at h3
      refine h3.congr fun κ => ?_
      rw [← limitSum_add_mul hV.pos (h1.memLp 0 (Nat.zero_le _)) (h1'.memLp 0 (Nat.zero_le _)) 1 κ]
      simp only [one_mul]
      rfl
  smul_mem' := by
    rintro c w ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h3 := isNearChain_zero.add_mul hV h1 c
      simp only [zero_add] at h3
      exact h3
    · have h3 := h2.const_mul c
      rw [mul_zero] at h3
      refine h3.congr fun κ => ?_
      have h4 := limitSum_add_mul (𝓕 := 𝓕) (s := s) (a := a) hV.pos MemLp.zero'
        (h1.memLp 0 (Nat.zero_le _)) c κ
      simp only [limitSum_zero, zero_add] at h4
      exact h4.symm

/-- A combination of solutions of `(h + c_i) W_i = D` starts a chain. -/
lemma isNearChain_combination
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hD : MemLp D 2 volume) {n : ℕ} {c : Fin n → ℝ}
    {W : Fin n → R3 → ℂ} (hW : ∀ i, IsWeakSolution mol (-c i : ℝ) (W i) D)
    (hWL : ∀ i, MemLp (W i) 2 volume) (hWN : ∀ i, VanishesBelow 𝓕 r N (W i)) {α : Fin n → ℂ}
    (hα : ∀ k < M, ∑ i, α i * (-c i : ℂ) ^ k = 0) :
    IsNearChain 𝓕 r Z V N M fun k y => ∑ i, α i * (-c i : ℂ) ^ k * W i y := by
  obtain ⟨B, hB⟩ := hV.bounded
  refine ⟨fun k _ => memLp_finsetSum _ fun i _ => (hWL i).const_mul _, fun k hk => ?_,
    fun k _ => VanishesBelow.sum _ hV.pos hWN hWL _⟩
  have h1 : ∀ i, MemLp (fun y => D y + ((-c i : ℝ) : ℂ) * W i y) 2 volume := fun i =>
    hD.add ((hWL i).const_mul _)
  refine (SolvesNear.sum Finset.univ hV.pos hV.measurable hB (fun i => (hW i).solvesNear hpot)
    hWL h1 fun i => α i * (-c i : ℂ) ^ k).congr (ae_of_all _ fun y _ => rfl)
    (ae_of_all _ fun y _ => ?_)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hα k hk, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The part of this chain on a level is a chain of multiples of one function. -/
lemma levelPart_combination (hO : OneElectronLevels) (hD : MemLp D 2 volume) {n : ℕ}
    {c : Fin n → ℝ} {W : Fin n → R3 → ℂ} (hW : ∀ i, IsWeakSolution mol (-c i : ℝ) (W i) D)
    (hWL : ∀ i, MemLp (W i) 2 volume)
    (hc : ∀ i b, (∃ u, IsBoundState mol b u) → 0 < b + c i) {α : Fin n → ℂ}
    (hα : ∀ k < M, ∑ i, α i * (-c i : ℂ) ^ k = 0) {b : ℝ} (hb : b < 0) :
    ∃ w lam, IsLevelPart mol b D w ∧ ∀ k ≤ M, ∀ w',
      IsLevelPart mol b (fun y => ∑ i, α i * (-c i : ℂ) ^ k * W i y) w' →
        w' = fun y => (b : ℂ) ^ k * lam * w y := by
  have hUL : ∀ k, MemLp (fun y => ∑ i, α i * (-c i : ℂ) ^ k * W i y) 2 volume := fun k =>
    memLp_finsetSum _ fun i _ => (hWL i).const_mul _
  obtain ⟨w, hw, -⟩ := exists_unique_levelPart_of_levels hO mol hb hD
  by_cases hbs : ∃ u, IsBoundState mol b u
  swap
  · refine ⟨w, 0, hw, fun k _ w' hw' => ?_⟩
    rw [hw'.1.resolve_right fun h => hbs ⟨w', h⟩]
    funext y; simp
  have hbc : ∀ i, (b : ℂ) + c i ≠ 0 := fun i => by
    have := hc i b hbs
    exact_mod_cast this.ne'
  refine ⟨w, ∑ i, α i * ((b : ℂ) + c i)⁻¹, hw, fun k hk w' hw' => ?_⟩
  refine (exists_unique_levelPart_of_levels hO mol hb (hUL k)).unique hw' ?_
  have hlam : ∀ k ≤ M, ∑ i, α i * (-c i : ℂ) ^ k * ((b : ℂ) + c i)⁻¹ =
      (b : ℂ) ^ k * ∑ i, α i * ((b : ℂ) + c i)⁻¹ := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih (by omega), Finset.mul_sum, ← sub_eq_zero,
        ← Finset.sum_sub_distrib, ← neg_eq_zero, ← hα k (by omega), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hbc i
      field_simp
      ring
  rw [isLevelPart_iff (hUL k)]
  refine ⟨hw.1.smul _, fun φ hφ => ?_⟩
  have h1 : ∀ i, ∫ y, inner ℂ (φ y) (W i y) =
      ((b : ℂ) + c i)⁻¹ * ∫ y, inner ℂ (φ y) (w y) := fun i => by
    rw [← ((isLevelPart_iff hD).1 hw).2 φ hφ,
      ← (hW i).integral_inner (hWL i) hD (Or.inr hφ), inv_mul_cancel_left₀ (hbc i)]
  have h2 : ∀ (x : ℂ) (f : R3 → ℂ), ∫ y, inner ℂ (φ y) (x * f y) =
      x * ∫ y, inner ℂ (φ y) (f y) := fun x f => by
    rw [← integral_const_mul]
    simp only [← smul_eq_mul, inner_smul_right]
  simp only [inner_sum]
  rw [integral_finsetSum _ fun i _ => integrable_inner hφ.memLp ((hWL i).const_mul _), h2,
    ← hlam k hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, h1]
  ring

/-- A chain is a limit of chains from the levels, near the nucleus. -/
theorem limitSum_of_levels (hC : Continuum) (hmol : 0 < mol.numNuclei)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) (hM : ∀ x ∈ s, x.1 + N x.2.2 + 5 ≤ M)
    {U : ℕ → R3 → ℂ} (hU : IsNearChain 𝓕 r Z V N M U) (hUL : ∀ k, MemLp (U k) 2 volume)
    {t : ℝ} (ht : 0 < t) (hUt : ∀ k, HasWeight t (U k))
    (hlev : ∀ b < 0, ∃ w lam, IsInLevel mol b w ∧ VanishesBelow 𝓕 r N w ∧
      Tendsto (limitSum 𝓕 r s a w) atTop (𝓝 0) ∧
      ∀ k ≤ M, ∀ w', IsLevelPart mol b (U k) w' → w' = fun y => (b : ℂ) ^ k * lam * w y) :
    Tendsto (limitSum 𝓕 r s a (U 0)) atTop (𝓝 0) := by
  have hr := hV.pos
  obtain ⟨B, hB⟩ := hV.bounded
  set S : Set R3 := Metric.closedBall 0 r with hS
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hin : ∀ (f : R3 → ℂ), ∀ y, ‖y‖ ≤ r → f y = S.indicator f y := fun f y hy =>
    (indicator_of_mem (by simpa [S] using hy) f).symm
  have hSL : ∀ {f : R3 → ℂ}, MemLp f 2 volume → MemLp (S.indicator f) 2 volume := fun hf =>
    hf.indicator hSm.nullMeasurableSet
  have hpair : ∀ f g : R3 → ℂ, ∫ y, inner ℂ (g y) (S.indicator f y) =
      ∫ y, inner ℂ (S.indicator g y) (f y) := fun f g => by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ S <;> simp [hy]
  have hval : ∀ k ≤ M, (Fin.ofNat (M + 1) k : ℕ) = k := fun k hk =>
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)
  have key : ∀ g : Fin (M + 1) → R3 → ℂ, (∀ i, MemLp (g i) 2 volume) →
      (∀ w ∈ zeroChains a s Z N M hV, ∑ i, ∫ y, inner ℂ (g i y) (w i y) = 0) →
      ∑ i, ∫ y, inner ℂ (g i y) (S.indicator (U i) y) = 0 := by
    intro g hg horth
    simp only [hpair]
    refine hC mol hmol (M + 1) (fun k => S.indicator (g k)) (fun k => U k) t
      (fun k => hSL (hg k)) (fun k => ?_) ht (fun k => hUt k) fun b hb w' hw' => ?_
    · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
        support_indicator_subset
    obtain ⟨w, lam, hw, h4, h5, h3⟩ := hlev b hb
    have hwL := hw.memLp
    simp only [← hpair]
    have h3' : ∀ k ≤ M, w' (Fin.ofNat (M + 1) k) = fun y => (b : ℂ) ^ k * lam * w y := by
      intro k hk
      have h := h3 _ (by rw [hval k hk]; exact hk) _ (hw' (Fin.ofNat (M + 1) k))
      rwa [hval k hk] at h
    refine horth (fun k => S.indicator (w' k)) ⟨?_, ?_⟩
    · have h6 : IsNearChain 𝓕 r Z V N M fun k y => (b : ℂ) ^ k * lam * w y := by
        refine ⟨fun k _ => hwL.const_mul _, fun k _ => ?_, fun k _ => h4.const_mul _⟩
        refine (((isWeakSolution_level hw).solvesNear hpot).const_mul hr hV.measurable hB
          hwL (by simpa using hwL.const_mul (b : ℂ)) ((b : ℂ) ^ k * lam)).congr
          (ae_of_all _ fun y _ => rfl) (ae_of_all _ fun y _ => ?_)
        rw [pow_succ]; ring
      refine h6.congr hr (fun k hk => ae_of_all _ fun y hy => ?_) fun k _ =>
        hSL (hw' (Fin.ofNat (M + 1) k)).1.memLp
      change _ = S.indicator (w' (Fin.ofNat (M + 1) k)) y
      rw [← hin _ y hy, h3' k hk]
    · change Tendsto (limitSum 𝓕 r s a (S.indicator (w' (Fin.ofNat (M + 1) 0)))) atTop (𝓝 0)
      rw [← limitSum_congr hr (ae_of_all _ (hin _)), h3' 0 (Nat.zero_le _)]
      refine (h5.const_mul ((b : ℂ) ^ 0 * lam)).congr' ?_ |>.trans (by rw [mul_zero])
      exact Eventually.of_forall fun κ => (limitSum_const_mul _ κ).symm
  rw [limitSum_congr hr (ae_of_all _ (hin (U 0)))]
  refine limitSum_tendsto_zero (u := fun k => S.indicator (U k)) hV hN hs hM
    (hU.congr hr (fun k _ => ae_of_all _ (hin (U k))) fun k _ => hSL (hUL k)) fun ε hε => ?_
  obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := exists_approx_of_orthogonal (zeroChains a s Z N M hV)
    (fun w hw i => by simpa using hw.1.memLp i (Nat.lt_succ_iff.1 i.2))
    (U := fun k => S.indicator (U k)) (fun k => hSL (hUL k)) key hε
  refine ⟨_, hw1, hw2, fun k hk => ?_⟩
  have h := hw3 (Fin.ofNat (M + 1) k)
  rwa [hval k hk] at h

/-- **From the levels to combinations of resolvents.** -/
theorem limitSum_combination (hC : Continuum) (hO : OneElectronLevels) (hmol : 0 < mol.numNuclei)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) (hM : ∀ x ∈ s, x.1 + N x.2.2 + 5 ≤ M)
    (hD : MemLp D 2 volume)
    (hlev : ∀ b < 0, ∀ w, IsLevelPart mol b D w →
      VanishesBelow 𝓕 r N w ∧ Tendsto (limitSum 𝓕 r s a w) atTop (𝓝 0))
    {n : ℕ} {c : Fin n → ℝ} {W : Fin n → R3 → ℂ}
    (hW : ∀ i, IsWeakSolution mol (-c i : ℝ) (W i) D) (hWt : ∀ i, ∃ t > 0, HasWeight t (W i))
    (hWN : ∀ i, VanishesBelow 𝓕 r N (W i))
    (hc : ∀ i b, (∃ u, IsBoundState mol b u) → 0 < b + c i) {α : Fin n → ℂ}
    (hα : ∀ k < M, ∑ i, α i * (-c i : ℂ) ^ k = 0) :
    Tendsto (limitSum 𝓕 r s a fun y => ∑ i, α i * W i y) atTop (𝓝 0) := by
  have hWL : ∀ i, MemLp (W i) 2 volume := fun i => by
    obtain ⟨t, ht, h⟩ := hWt i
    exact h.memLp ht.le
  obtain ⟨t, ht, h1⟩ : ∃ t > 0, ∀ i, HasWeight t (W i) := by
    choose t ht hWt using hWt
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i₀, h1⟩ := Finite.exists_min t
      exact ⟨t i₀, ht i₀, fun i => (hWt i).mono (h1 i)⟩
  have h2 := limitSum_of_levels (U := fun k y => ∑ i, α i * (-c i : ℂ) ^ k * W i y) hC hmol hpot hV
    hN hs hM (isNearChain_combination hpot hV hD hW hWL hWN hα)
    (fun k => memLp_finsetSum _ fun i _ => (hWL i).const_mul _) ht
    (fun k => (HasWeight.sum Finset.univ fun i _ => (h1 i).const_smul (α i * (-c i : ℂ) ^ k)).1)
    fun b hb => by
      obtain ⟨w, lam, hw, h3⟩ := levelPart_combination hO hD hW hWL hc hα hb
      exact ⟨w, lam, hw.1, (hlev b hb w hw).1, (hlev b hb w hw).2, h3⟩
  simpa only [pow_zero, mul_one] using h2

/-- Coefficients that cancel the powers of an arithmetic progression. -/
lemma exists_alternating (M : ℕ) : ∃ α : Fin (M + 1) → ℂ, α 0 = 1 ∧
    ∀ c C : ℂ, C ≠ 0 → ∀ k < M, ∑ i, α i * (-(c + (i : ℕ) * C)) ^ k = 0 := by
  refine ⟨fun i => (-1) ^ M * ((-1) ^ (M - (i : ℕ)) * (M.choose i : ℂ)), ?_, fun c C hC k hk => ?_⟩
  · simp [← mul_pow]
  · have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℂ) hk) (c / C)
    rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1) ^ M * ((-1) ^ (M - i) * (M.choose i : ℂ)) *
      (-(c + (i : ℕ) * C)) ^ k)]
    have h1 := congrArg (((-1 : ℂ) ^ M * (-C) ^ k) * ·) h
    simp only [mul_zero, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : -(c + (i : ℕ) * C) = -C * (c / C + i • 1) := by
      field_simp
      simp [mul_comm C]
    rw [h2, mul_pow, zsmul_eq_mul]
    push_cast
    ring

/-- **From the levels to the resolvent.** The limits are small for large `c`. -/
theorem limitSum_resolvent (hC : Continuum) (hO : OneElectronLevels) (hmol : 0 < mol.numNuclei)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (hs : ∀ x ∈ s, 2 * x.2.1 + x.2.2 = N x.2.2) (hD : MemLp D 2 volume)
    (hlev : ∀ b < 0, ∀ w, IsLevelPart mol b D w →
      VanishesBelow 𝓕 r N w ∧ Tendsto (limitSum 𝓕 r s a w) atTop (𝓝 0))
    {c₁ : ℝ} (hc : ∀ c ≥ c₁, ∀ b, (∃ u, IsBoundState mol b u) → 0 < b + c) {W : ℝ → R3 → ℂ}
    (hW : ∀ c ≥ c₁, IsWeakSolution mol (-c : ℝ) (W c) D ∧ (∃ t > 0, HasWeight t (W c)) ∧
      VanishesBelow 𝓕 r N (W c))
    (hsmall : ∀ ε > 0, ∃ c₂, ∀ c ≥ c₂, ∃ T : ℂ,
      Tendsto (limitSum 𝓕 r s a (W c)) atTop (𝓝 T) ∧ ‖T‖ ≤ ε) :
    ∀ c ≥ c₁, Tendsto (limitSum 𝓕 r s a (W c)) atTop (𝓝 0) := by
  intro c hc1
  set M := ∑ x ∈ s, (x.1 + N x.2.2 + 5) with hMdef
  have hM : ∀ x ∈ s, x.1 + N x.2.2 + 5 ≤ M := fun x hx =>
    Finset.single_le_sum (f := fun x : ℕ × ℕ × ℕ => x.1 + N x.2.2 + 5) (fun _ _ => Nat.zero_le _) hx
  obtain ⟨α, hα0, hα⟩ := exists_alternating M
  have hWL : ∀ c ≥ c₁, MemLp (W c) 2 volume := fun c hc => by
    obtain ⟨t, ht, h⟩ := (hW c hc).2.1
    exact h.memLp ht.le
  have key : ∀ ε > 0, ∃ T : ℂ, Tendsto (limitSum 𝓕 r s a (W c)) atTop (𝓝 T) ∧ ‖T‖ ≤ ε := by
    intro ε hε
    have hα1 : 0 ≤ ∑ i, ‖α i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨c₂, h2⟩ := hsmall (ε / (∑ i, ‖α i‖ + 1)) (by positivity)
    obtain ⟨C, hC1, hC2⟩ : ∃ C : ℝ, 0 < C ∧ c₂ ≤ c + C :=
      ⟨max 1 (c₂ - c), by positivity, by linarith [le_max_right 1 (c₂ - c)]⟩
    let c' : Fin (M + 1) → ℝ := fun i => c + (i : ℕ) * C
    have hc' : ∀ i, c₁ ≤ c' i := fun i => by
      have : 0 ≤ ((i : ℕ) : ℝ) * C := by positivity
      simp only [c']; linarith
    have h3 := limitSum_combination (M := M) (n := M + 1) (c := c') (W := fun i => W (c' i))
      (α := α) hC hO hmol hpot hV hN hs hM hD hlev (fun i => (hW _ (hc' i)).1)
      (fun i => (hW _ (hc' i)).2.1) (fun i => (hW _ (hc' i)).2.2) (fun i => hc _ (hc' i))
      fun k hk => by
        simpa [c'] using hα c C (by exact_mod_cast hC1.ne') k hk
    choose T hT hTn using fun i : Fin M => h2 (c' i.succ) (by
      have : C ≤ ((i.succ : Fin (M + 1)) : ℕ) * C := le_mul_of_one_le_left hC1.le (by simp)
      simp only [c']; linarith)
    refine ⟨-∑ i : Fin M, α i.succ * T i, ?_, ?_⟩
    · have h4 := h3.sub (tendsto_finsetSum Finset.univ fun i _ => (hT i).const_mul (α i.succ))
      rw [zero_sub] at h4
      refine h4.congr fun κ => ?_
      rw [limitSum_sum hV.pos fun i => hWL _ (hc' i), Fin.sum_univ_succ, hα0, one_mul,
        add_sub_cancel_right]
      simp [c']
    · rw [norm_neg]
      calc _ ≤ ∑ i : Fin M, ‖α i.succ‖ * (ε / (∑ i, ‖α i‖ + 1)) := by
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hTn i) (norm_nonneg _)
        _ ≤ (∑ i, ‖α i‖) * (ε / (∑ i, ‖α i‖ + 1)) := by
            rw [← Finset.sum_mul, Fin.sum_univ_succ (f := fun i => ‖α i‖)]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [norm_nonneg (α 0)]
        _ = (∑ i, ‖α i‖) / (∑ i, ‖α i‖ + 1) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).2 (by linarith)) hε.le
        _ = ε := one_mul ε
  obtain ⟨T, hT, -⟩ := key 1 one_pos
  suffices h0 : T = 0 by rwa [h0] at hT
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨T', hT', h⟩ := key ε hε
  rw [tendsto_nhds_unique hT hT', zero_add]
  exact h

/-- The moments of `D` have the size that belongs to the derivative of a function with a zero of the
order `N`, up to a factor `κ^{1/4}`. -/
def HasDerivativeSize (𝓕 : Frame) (r : ℝ) (N : ℕ → ℕ) (D : R3 → ℂ) : Prop :=
  ∀ i j k q, moment 𝓕 r D i j k (q + 1) =O[atTop] fun κ : ℝ =>
    κ ^ (-(naturalSize N i k q + 3 / 4))

/-- A smaller order allows larger moments. -/
lemma HasDerivativeSize.mono {N' : ℕ → ℕ} (h : HasDerivativeSize 𝓕 r N D) (hN : ∀ k, N' k ≤ N k) :
    HasDerivativeSize 𝓕 r N' D := fun i j k q => by
  refine (h i j k q).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with κ hκ
  have hκ0 : 0 < κ := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hκ0.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hκ0.le _)]
  refine Real.rpow_le_rpow_of_exponent_le hκ ?_
  have : (N' k : ℝ) ≤ N k := by exact_mod_cast hN k
  simp only [naturalSize]
  linarith

/-- **The limits of the resolvent are small for large `c`.** -/
theorem exists_resolvent_limit (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (hD : MemLp D 2 volume)
    (hDs : HasDerivativeSize 𝓕 r N D) {c₁ : ℝ} (hc₁ : 0 < c₁) {W : ℝ → R3 → ℂ}
    (hW : ∀ c ≥ c₁, IsWeakSolution mol (-c : ℝ) (W c) D ∧ MemLp (W c) 2 volume ∧
      l2Norm (W c) ≤ 2 / c * l2Norm D ∧ VanishesBelow 𝓕 r N (W c)) {i j k : ℕ}
    (hX : 2 * j + k = N k) {ε : ℝ} (hε : 0 < ε) : ∃ c₂, ∀ c ≥ c₂, ∃ T : ℂ,
      Tendsto (fun κ : ℝ => κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r (W c) i j k 0 κ) atTop
        (𝓝 T) ∧ ‖T‖ ≤ ε := by
  refine IsShiftedFamily.exists_limit (Z := Z) (F := D) (α := 7 / 4) (K := 4 * l2Norm D + 1) hV hN
    ⟨by norm_num, by linarith [l2Norm_nonneg D], hc₁, integrableOn_ball hD, fun i j k q => ?_,
      fun c hc => (hW c hc).2.1, fun c hc h1 => ?_, fun c hc => ?_, fun c hc => (hW c hc).2.2.2⟩
    hX hε
  · convert hDs i j k q using 3
    ring
  · have hc0 : 0 < c := hc₁.trans_le hc
    have h0 : 0 < √(2 * c) := by positivity
    have h2 : 2 / c = 4 * √(2 * c) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg h0.le, Real.rpow_two, Real.sq_sqrt (by positivity)]
      field_simp
      norm_num
    have h3 : √(2 * c) ^ (-2 : ℝ) ≤ √(2 * c) * √(2 * c) ^ (-(7 / 4) : ℝ) := by
      nth_rw 2 [← Real.rpow_one √(2 * c)]
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    calc l2Norm (W c) ≤ 4 * l2Norm D * √(2 * c) ^ (-2 : ℝ) := by
          refine (hW c hc).2.2.1.trans (le_of_eq ?_)
          rw [h2]; ring
      _ ≤ (4 * l2Norm D + 1) * (√(2 * c) * √(2 * c) ^ (-(7 / 4) : ℝ)) := by
          gcongr <;> linarith [l2Norm_nonneg D]
      _ = _ := by ring
  · simpa using (hW c hc).1.solvesNear hpot

/-- **What the levels do not see, the resolvent does not see.** -/
theorem vanishesBelow_resolvent (hC : Continuum) (hO : OneElectronLevels) (hmol : 0 < mol.numNuclei)
    (hpot : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = Z / ‖y‖ + V y)
    (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (hD : MemLp D 2 volume)
    (hDs : HasDerivativeSize 𝓕 r N D) (hlev : ∀ b < 0, ∀ w, IsLevelPart mol b D w →
      VanishesBelow 𝓕 r N w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hc : ∀ c ≥ c₁, ∀ b, (∃ u, IsBoundState mol b u) → 0 < b + c) {W : ℝ → R3 → ℂ}
    (hW : ∀ c ≥ c₁, IsWeakSolution mol (-c : ℝ) (W c) D ∧ (∃ t > 0, HasWeight t (W c)) ∧
      l2Norm (W c) ≤ 2 / c * l2Norm D) : ∀ c ≥ c₁, VanishesBelow 𝓕 r N (W c) := by
  have hWL : ∀ c ≥ c₁, MemLp (W c) 2 volume := fun c hc => by
    obtain ⟨t, ht, h⟩ := (hW c hc).2.1
    exact h.memLp ht.le
  have key : ∀ n : ℕ, ∀ c ≥ c₁, VanishesBelow 𝓕 r (fun k => min n (N k)) (W c) := by
    intro n
    induction n with
    | zero => exact fun c _ i j k h => by simp at h
    | succ n ih =>
      intro c hcc i j k h
      rcases Nat.lt_or_ge (2 * j + k) (min n (N k)) with h1 | h1
      · exact ih c hcc i j k h1
      have h2 : 2 * j + k = min n (N k) := by dsimp only at h; omega
      have h3 : 2 * j + k < N k := by dsimp only at h; omega
      have hN' : IsWeight fun k => min n (N k) :=
        ⟨fun k => by simp only [hN.period], fun k => by have := hN.step k; omega⟩
      have h4 := limitSum_resolvent (𝓕 := 𝓕) (s := {(i, j, k)}) (a := fun _ => 1) hC hO hmol hpot hV
        hN' (by simpa using h2) hD (fun b hb w hw => ⟨fun i j k h =>
          hlev b hb w hw i j k (h.trans_le (min_le_right _ _)), by
            rw [limitSum_singleton]; exact hlev b hb w hw i j k h3⟩) hc
        (fun c hc => ⟨(hW c hc).1, (hW c hc).2.1, ih c hc⟩) (fun ε hε => by
          simp only [limitSum_singleton]
          exact exists_resolvent_limit hpot hV hN' hD
            (hDs.mono fun k => min_le_right _ _) hc₁ (fun c hc => ⟨(hW c hc).1, hWL c hc,
              (hW c hc).2.2, ih c hc⟩) (i := i) h2 hε) c hcc
      rwa [limitSum_singleton] at h4
  intro c hcc i j k h
  exact key (N k) c hcc i j k (by simpa using h)

end MolecularGround
