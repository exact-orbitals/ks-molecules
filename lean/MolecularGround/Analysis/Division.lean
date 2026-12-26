module

public import MolecularGround.Eigenvectors
public import MolecularGround.Analysis.SoftForm

/-!
# Blocks of a configuration and divisions of the electrons

Rules for the positions of single electrons and for a division of the electrons into those that
leave and those that stay: `Division.join` puts both parts together, and the inner product is the
sum of the inner products of the parts.
-/

open Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-! ## Blocks -/

lemma pos_add (x y : Config n) (j : Fin n) : pos (x + y) j = pos x j + pos y j := rfl

lemma pos_sub (x y : Config n) (j : Fin n) : pos (x - y) j = pos x j - pos y j := rfl

lemma pos_smul (r : ℝ) (x : Config n) (j : Fin n) : pos (r • x) j = r • pos x j := rfl

lemma pos_zero (j : Fin n) : pos (0 : Config n) j = 0 := rfl

lemma ext_pos {x y : Config n} (h : ∀ j, pos x j = pos y j) : x = y := by
  ext ⟨j, a⟩
  exact congrArg (fun p : R3 => p a) (h j)

lemma inner_eq_sum_pos (x y : Config n) : ⟪x, y⟫_ℝ = ∑ j, ⟪pos x j, pos y j⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

lemma exists_pos_ne_zero {x : Config n} (hx : x ≠ 0) : ∃ j, pos x j ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (ext_pos h)

/-- The configuration `x` with all electrons but `j` moved to zero. -/
def block (j : Fin n) (x : Config n) : Config n :=
  WithLp.toLp 2 fun p => if p.1 = j then x p else 0

lemma pos_block_self (j : Fin n) (x : Config n) : pos (block j x) j = pos x j := by
  ext a
  simp [pos, block]

lemma pos_block_of_ne {i j : Fin n} (hij : i ≠ j) (x : Config n) : pos (block j x) i = 0 := by
  ext a
  simp [pos, block, hij]

/-- If only electron `j` moves in `v`, the inner product with `v` sees only this electron. -/
lemma inner_of_single {v : Config n} {j : Fin n} (hv : ∀ i, i ≠ j → pos v i = 0) (x : Config n) :
    ⟪v, x⟫_ℝ = ⟪pos v j, pos x j⟫_ℝ := by
  rw [inner_eq_sum_pos]
  refine Finset.sum_eq_single j (fun i _ hi => ?_) fun hj => absurd (Finset.mem_univ j) hj
  rw [hv i hi, inner_zero_left]

lemma norm_of_single {v : Config n} {j : Fin n} (hv : ∀ i, i ≠ j → pos v i = 0) :
    ‖v‖ = ‖pos v j‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_of_single hv, real_inner_self_eq_norm_sq]

/-- Some electron is at least at the distance `‖x‖ / n`. -/
lemma exists_norm_le_mul_norm_pos {x : Config n} (hx : x ≠ 0) :
    ∃ j, pos x j ≠ 0 ∧ ‖x‖ ≤ n * ‖pos x j‖ := by
  obtain ⟨i, hi⟩ := exists_pos_ne_zero hx
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖pos x j‖)
    ⟨i, Finset.mem_univ i⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  refine ⟨j, norm_pos_iff.1 ((norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))), ?_⟩
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  calc ‖x‖ ^ 2 = ∑ i, ‖pos x i‖ ^ 2 := (sum_norm_pos_sq x).symm
    _ ≤ ∑ _i : Fin n, ‖pos x j‖ ^ 2 :=
      Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hj i hi) 2
    _ = n * ‖pos x j‖ ^ 2 := by simp
    _ ≤ (n * ‖pos x j‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hn two_ne_zero) (sq_nonneg _)

/-! ## Divisions -/

namespace Division

variable {m q : ℕ} (e : Division n m q)

lemma pos_leaving (x : Config n) (i : Fin m) : pos (e.leaving x) i = pos x (e (Sum.inl i)) := rfl

lemma pos_staying (x : Config n) (i : Fin q) : pos (e.staying x) i = pos x (e (Sum.inr i)) := rfl

lemma pos_join_inl (X : Config m) (y : Config q) (i : Fin m) :
    pos (e.join X y) (e (Sum.inl i)) = pos X i := by
  ext a
  simp [pos, join]

lemma pos_join_inr (X : Config m) (y : Config q) (i : Fin q) :
    pos (e.join X y) (e (Sum.inr i)) = pos y i := by
  ext a
  simp [pos, join]

lemma leaving_join (X : Config m) (y : Config q) : e.leaving (e.join X y) = X :=
  ext_pos fun i => by rw [pos_leaving, pos_join_inl]

lemma staying_join (X : Config m) (y : Config q) : e.staying (e.join X y) = y :=
  ext_pos fun i => by rw [pos_staying, pos_join_inr]

lemma join_leaving_staying (x : Config n) : e.join (e.leaving x) (e.staying x) = x :=
  ext_pos fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · rw [pos_join_inl, pos_leaving]
    · rw [pos_join_inr, pos_staying]

lemma leaving_smul (r : ℝ) (x : Config n) : e.leaving (r • x) = r • e.leaving x := rfl

lemma staying_smul (r : ℝ) (x : Config n) : e.staying (r • x) = r • e.staying x := rfl

lemma join_smul_zero (r : ℝ) (X : Config m) : e.join (r • X) 0 = r • e.join X 0 :=
  ext_pos fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · rw [pos_smul, pos_join_inl, pos_join_inl, pos_smul]
    · rw [pos_smul, pos_join_inr, pos_join_inr, pos_zero, smul_zero]

lemma continuous_leaving : Continuous e.leaving := by
  unfold leaving select
  fun_prop

lemma continuous_staying : Continuous e.staying := by
  unfold staying select
  fun_prop

lemma continuous_join_zero : Continuous fun X : Config m => e.join X 0 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  rcases e.symm p.1 with i | i
  · exact (by fun_prop : Continuous fun X : Config m => X (i, p.2))
  · exact continuous_const

lemma inner_eq (x y : Config n) :
    ⟪x, y⟫_ℝ = ⟪e.leaving x, e.leaving y⟫_ℝ + ⟪e.staying x, e.staying y⟫_ℝ := by
  rw [inner_eq_sum_pos, ← e.sum_comp, Fintype.sum_sum_type, inner_eq_sum_pos, inner_eq_sum_pos]
  rfl

lemma norm_sq_eq (x : Config n) : ‖x‖ ^ 2 = ‖e.leaving x‖ ^ 2 + ‖e.staying x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, e.inner_eq x x]

lemma norm_le_add (x : Config n) : ‖x‖ ≤ ‖e.leaving x‖ + ‖e.staying x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [e.norm_sq_eq x]
  nlinarith [norm_nonneg (e.leaving x), norm_nonneg (e.staying x)]

lemma inner_join_zero (X : Config m) (x : Config n) : ⟪e.join X 0, x⟫_ℝ = ⟪X, e.leaving x⟫_ℝ := by
  rw [e.inner_eq, leaving_join, staying_join, inner_zero_left, add_zero]

lemma norm_join_zero (X : Config m) : ‖e.join X 0‖ = ‖X‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e.norm_sq_eq, leaving_join, staying_join, norm_zero]
  ring

end Division

end MolecularGround
