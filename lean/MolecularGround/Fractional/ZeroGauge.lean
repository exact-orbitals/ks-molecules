module

public import MolecularGround.Analysis.FiniteRank

/-!
# The zero-gauge orbital equations

The mass-changing variations fix the signs of the occupied energies
and put the Fermi boundary at zero. The number-preserving variations
still supply the orbital equations and filled-space rotation.
-/

open scoped InnerProductSpace

public section

namespace MolecularGround.Fractional

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J : V →ₗ[ℝ] H} {φ : ℕ → V} {n : ℕ → ℝ} {F : Finset ℕ}
  {q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The form does not decrease under admissible finite-rank changes of any trace. -/
@[expose] def MinimizesFiniteRank (J : V →ₗ[ℝ] H) (φ : ℕ → V) (n : ℕ → ℝ)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∀ (m : ℕ) (a b : Fin m → V),
    (∀ f, ∑' i, n i * ⟪J (φ i), f⟫_ℝ ^ 2 +
      2 * ∑ k, ⟪J (a k), f⟫_ℝ * ⟪J (b k), f⟫_ℝ ∈ Set.Icc 0 (2 * ‖f‖ ^ 2)) →
    0 ≤ ∑ k, q (a k) (b k)

private theorem rankOne_nonneg (h : MinimizesFiniteRank J φ n q) {a : V} {s : ℝ}
    (hcap : ∀ f, ∑' i, n i * ⟪J (φ i), f⟫_ℝ ^ 2 +
      s * ⟪J a, f⟫_ℝ ^ 2 ∈ Set.Icc 0 (2 * ‖f‖ ^ 2)) :
    0 ≤ s * q a a := by
  have htrial := h 1 (fun _ => (s / 2) • a) (fun _ => a) (by
    intro f
    simp only [Fin.sum_univ_one, map_smul, real_inner_smul_left, mul_assoc]
    rw [← mul_assoc 2 (s / 2), show 2 * (s / 2) = s by ring, ← pow_two]
    exact hcap f)
  simp only [Fin.sum_univ_one, map_smul, LinearMap.smul_apply, smul_eq_mul] at htrial
  linarith

/-- Additions on the unfilled subspace and removals from occupied orbitals
give the signs needed at the zero of the Fermi energy. -/
theorem zeroGauge_signs (h : IsFiniteRankMinimizer J φ n F q)
    (hfree : MinimizesFiniteRank J φ n q) :
    (∀ a, (∀ j ∈ F, ⟪J (φ j), J a⟫_ℝ = 0) → 0 ≤ q a a) ∧
      ∀ i, n i ≠ 0 → q (φ i) (φ i) ≤ 0 := by
  obtain ⟨δ, hδ, hgap⟩ := exists_form_gap h.nonneg h.le_two h.summable h.mem_iff h.orthonormal
  have hproj (f : H) := sum_inner_sq_le h.orthonormal (fun i hi => h.ne_zero hi) f
  have hbase0 (f : H) : 0 ≤ ∑' i, n i * ⟪J (φ i), f⟫_ℝ ^ 2 :=
    tsum_nonneg fun i => mul_nonneg (h.nonneg i) (sq_nonneg _)
  have hbase (f : H) : (∑' i, n i * ⟪J (φ i), f⟫_ℝ ^ 2) ≤ 2 * ‖f‖ ^ 2 :=
    (hgap f).2.trans (sub_le_self _ (mul_nonneg hδ.le (sub_nonneg.2 (hproj f))))
  constructor
  · intro a ha
    let s := δ / (‖J a‖ ^ 2 + 1)
    have hs : 0 < s := div_pos hδ (by positivity)
    have hsd : s * ‖J a‖ ^ 2 ≤ δ := by
      dsimp [s]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    refine nonneg_of_mul_nonneg_right (rankOne_nonneg hfree (s := s) (a := a) ?_) hs
    intro f
    have hcs := inner_sq_le_of_orthogonal
      (fun i hi j hj => h.orthonormal i j (h.ne_zero hi) (h.ne_zero hj)) ha f
    have hcap : s * ⟪J a, f⟫_ℝ ^ 2 ≤ δ * (‖f‖ ^ 2 - ∑ i ∈ F, ⟪J (φ i), f⟫_ℝ ^ 2) :=
      (mul_le_mul_of_nonneg_left hcs hs.le).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsd (sub_nonneg.2 (hproj f)))
    exact ⟨add_nonneg (hbase0 f) (mul_nonneg hs.le (sq_nonneg _)), by
      linarith [(hgap f).2]⟩
  · intro i hi
    have hni : 0 < n i := (h.nonneg i).lt_of_ne' hi
    have hremove := rankOne_nonneg hfree (s := -n i) (a := φ i) (by
      intro f
      have hsingle : n i * ⟪J (φ i), f⟫_ℝ ^ 2 ≤ ∑' j, n j * ⟪J (φ j), f⟫_ℝ ^ 2 := by
        simpa using sum_le_hasSum ({i} : Finset ℕ)
          (fun j _ => mul_nonneg (h.nonneg j) (sq_nonneg _)) (hgap f).1.hasSum
      rw [neg_mul, ← sub_eq_add_neg]
      exact ⟨sub_nonneg.2 hsingle, (sub_le_self _ (mul_nonneg hni.le (sq_nonneg _))).trans (hbase f)⟩)
    rw [neg_mul, neg_nonneg] at hremove
    exact nonpos_of_mul_nonpos_right hremove hni

/-- Once the filled block is diagonal, the occupied vectors solve the orbital
equations with nonpositive energies. The partially occupied energies vanish. -/
theorem zeroGauge_equations (h : IsFiniteRankMinimizer J φ n F q)
    (hfree : MinimizesFiniteRank J φ n q) (hne : ∃ i, n i ≠ 0)
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → q (φ i) (φ j) = 0) :
    (∀ i, n i ≠ 0 → q (φ i) (φ i) ≤ 0 ∧ (i ∉ F → q (φ i) (φ i) = 0)) ∧
    (∀ i, n i ≠ 0 → ∀ a, q a (φ i) = q (φ i) (φ i) * ⟪J a, J (φ i)⟫_ℝ) ∧
    ∀ a, ∑ i ∈ F, q (φ i) (φ i) * ⟪J a, J (φ i)⟫_ℝ ^ 2 ≤ q a a := by
  classical
  obtain ⟨hpos, hneg⟩ := zeroGauge_signs h hfree
  obtain ⟨_, _, heq, _⟩ := h.equations hne hd
  refine ⟨fun i hi => ⟨hneg i hi, fun hiF => (hneg i hi).antisymm (hpos _ ?_)⟩, heq, ?_⟩
  · intro j hj
    rw [h.orthonormal j i (h.ne_zero hj) hi, ite_eq_right (ne_of_mem_of_not_mem hj hiF)]
  · intro a
    let c := fun i => ⟪J a, J (φ i)⟫_ℝ
    let r := a - ∑ i ∈ F, c i • φ i
    have hr : ∀ j ∈ F, ⟪J (φ j), J r⟫_ℝ = 0 := by
      intro j hj
      simp only [r, map_sub, map_sum, map_smul, inner_sub_right, inner_sum, inner_smul_right]
      rw [Finset.sum_congr rfl fun i hi => by rw [h.orthonormal j i (h.ne_zero hj) (h.ne_zero hi)]]
      simp [hj, c, real_inner_comm (J (φ j))]
    have hqr : ∀ i ∈ F, q r (φ i) = 0 := fun i hi => by
      rw [heq i (h.ne_zero hi), real_inner_comm, hr i hi, mul_zero]
    have h1 : q r r = q r a := by
      nth_rw 2 [show r = a - ∑ i ∈ F, c i • φ i from rfl]
      simp only [map_sub, map_sum, map_smul, smul_eq_mul]
      have hzero : ∑ i ∈ F, c i * q r (φ i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hqr i hi, mul_zero]
      rw [hzero, sub_zero]
    have h2 : q r a = q a a - ∑ i ∈ F, q (φ i) (φ i) * c i ^ 2 := by
      rw [show r = a - ∑ i ∈ F, c i • φ i from rfl]
      simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h.symm, heq i (h.ne_zero hi)]
      dsimp [c]
      ring
    have hlower := hpos r hr
    rwa [h1, h2, sub_nonneg] at hlower

/-- Rotating the filled block preserves the admissibility of every finite-rank test. -/
theorem MinimizesFiniteRank.rotate (h : MinimizesFiniteRank J φ n q)
    (hm : IsFiniteRankMinimizer J φ n F q) {U : Matrix F F ℝ} (hU : U * U.transpose = 1) :
    MinimizesFiniteRank J (MolecularGround.rotate F U φ) n q := by
  intro m a b hab
  refine h m a b fun f => ?_
  obtain ⟨_, _, h1⟩ := exists_form_gap hm.nonneg hm.le_two hm.summable hm.mem_iff hm.orthonormal
  obtain ⟨_, _, h2⟩ := exists_form_gap hm.nonneg hm.le_two hm.summable hm.mem_iff
    (hm.rotated hU).orthonormal
  convert hab f using 2
  rw [← (h1 f).1.sum_add_tsum_subtype_compl F, ← (h2 f).1.sum_add_tsum_subtype_compl F]
  congr 1
  · have h3 := sum_sq_rotate (φ := φ) hU ((innerₗ H f).comp J)
    simp only [LinearMap.comp_apply, innerₗ_apply_apply, real_inner_comm _ f] at h3
    have h4 : ∀ g : ℕ → ℝ, ∑ i ∈ F, n i * g i = 2 * ∑ i ∈ F, g i := fun g => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(hm.mem_iff i).1 hi]
    rw [h4, h4, h3]
  · exact tsum_congr fun i => by rw [rotate_notMem i.2]

end MolecularGround.Fractional
