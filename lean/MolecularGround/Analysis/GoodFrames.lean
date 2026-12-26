module

public import MolecularGround.Analysis.Rotations
public import MolecularGround.Analysis.TurnedSolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Coordinate systems for all directions

For finitely many vectors different from zero there is an isometry of `ℝ³` such that no coordinate
of an image is zero (`exists_isometry_coordinates_ne_zero`): the coordinates of the images under the
reflection in the plane orthogonal to `v` are polynomials in `v` that are not zero, divided by
`|v|²`. By compactness, finitely many isometries are enough for all configurations of the region,
with one lower bound for the coordinates (`exists_finite_frames`).
-/

open Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- The coordinate `k` of `|v|² x - 2 ⟨v, x⟩ v` as a polynomial in `v`. -/
def reflectionPolynomial (x : R3) (k : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  (∑ i, .X i ^ 2) * .C (x k) - 2 * (∑ i, .C (x i) * .X i) * .X k

lemma eval_reflectionPolynomial (x : R3) (k : Fin 3) (v : R3) :
    (reflectionPolynomial x k).eval v = ‖v‖ ^ 2 * x k - 2 * ⟪v, x⟫_ℝ * v k := by
  simp [reflectionPolynomial, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, mul_comm]

lemma reflectionPolynomial_ne_zero {x : R3} (hx : x ≠ 0) (k : Fin 3) :
    reflectionPolynomial x k ≠ 0 := fun h => by
  have h1 : ∀ v : R3, ‖v‖ ^ 2 * x k - 2 * ⟪v, x⟫_ℝ * v k = 0 := fun v => by
    rw [← eval_reflectionPolynomial, h, map_zero]
  by_cases hk : x k = 0
  · -- another coordinate is not zero
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h2
      exact hx (PiLp.ext h2)
    have hik : i ≠ k := fun h => hi (h ▸ hk)
    have h2 := h1 (EuclideanSpace.single k 1 + EuclideanSpace.single i 1)
    simp [hk, inner_add_left, EuclideanSpace.inner_single_left, hik.symm, hi] at h2
  · obtain ⟨i, hi⟩ := exists_ne k
    have h2 := h1 (EuclideanSpace.single i 1)
    simp [hi.symm, hk] at h2

/-- **An isometry without zero coordinates.** -/
lemma exists_isometry_coordinates_ne_zero {κ : Type*} [Finite κ] {x : κ → R3}
    (hx : ∀ a, x a ≠ 0) : ∃ T : R3 ≃ₗᵢ[ℝ] R3, ∀ a k, T (x a) k ≠ 0 := by
  have := Fintype.ofFinite κ
  have h1 : ∏ a, ∏ k, reflectionPolynomial (x a) k ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun k _ =>
      reflectionPolynomial_ne_zero (hx a) k
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, (∏ a, ∏ k, reflectionPolynomial (x a) k).eval v ≠ 0 := by
    by_contra! h2
    exact h1 (MvPolynomial.funext fun v => by rw [h2, map_zero])
  simp only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at hv
  let v' : R3 := WithLp.toLp 2 v
  refine ⟨(ℝ ∙ v')ᗮ.reflection, fun a k h2 => hv a k ?_⟩
  have h3 := eval_reflectionPolynomial (x a) k v'
  change (reflectionPolynomial (x a) k).eval v = _ at h3
  rw [h3]
  rcases eq_or_ne v' 0 with h0 | h0
  · simp [h0]
  have h4 : (ℝ ∙ v')ᗮ.reflection (x a) = x a - (2 * (⟪v', x a⟫_ℝ / ‖v'‖ ^ 2)) • v' := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id, id, two_smul]
    module
  rw [h4] at h2
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h2
  have h5 : ‖v'‖ ≠ 0 := norm_ne_zero_iff.2 h0
  field_simp at h2
  linarith

/-- **Finitely many coordinate systems are enough.** -/
theorem exists_finite_frames {n : ℕ} (j : Fin n) {c : ℝ} (hc : 0 < c) :
    ∃ (F : Finset (R3 ≃ₗᵢ[ℝ] R3)) (c' : ℝ), 0 < c' ∧ ∀ x : Config n, 0 < ‖others j x‖ →
      (∀ i, i ≠ j → c * ‖others j x‖ ≤ ‖pos x i‖) →
        ∃ T ∈ F, ∀ i, i ≠ j → ∀ k, c' * ‖others j x‖ < |T (pos x i) k| := by
  classical
  let S : Set (Config n) := {y | ‖y‖ = 1 ∧ ∀ i, i ≠ j → c ≤ ‖pos y i‖}
  have hS : IsCompact S := by
    have h1 : IsClosed S := by
      simp only [S, ofPred_and, ofPred_forall]
      refine (isClosed_eq continuous_norm continuous_const).inter (isClosed_iInter fun i =>
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_pos i).norm)
    exact (isCompact_closedBall (0 : Config n) 1).of_isClosed_subset h1 fun y hy =>
      mem_closedBall_zero_iff.2 hy.1.le
  let U : (R3 ≃ₗᵢ[ℝ] R3) × ℕ → Set (Config n) := fun q =>
    ⋂ i, ⋂ k, {y | i ≠ j → 1 / ((q.2 : ℝ) + 1) < |q.1 (pos y i) k|}
  have hU : ∀ q, IsOpen (U q) := fun q => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun k => by
      by_cases hi : i = j
      · simp [hi]
      · simp only [ne_eq, hi, not_false_eq_true, true_implies]
        exact isOpen_lt continuous_const (((PiLp.continuous_apply 2 _ k).comp
          (q.1.continuous.comp (continuous_pos i))).abs)
  have hcov : S ⊆ ⋃ q, U q := fun y hy => by
    obtain ⟨T, hT⟩ := exists_isometry_coordinates_ne_zero (x := fun i : {i // i ≠ j} => pos y i)
      fun i h => by
        have h1 := hy.2 i i.2
        rw [h, norm_zero] at h1
        linarith
    have h1 : ∀ᶠ m : ℕ in Filter.atTop, ∀ i : {i // i ≠ j}, ∀ k,
        1 / ((m : ℝ) + 1) < |T (pos y i) k| := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (abs_pos.2 (hT i k)))
    obtain ⟨m, hm⟩ := h1.exists
    exact mem_iUnion.2 ⟨(T, m), mem_iInter₂.2 fun i k hi => hm ⟨i, hi⟩ k⟩
  obtain ⟨Q, hQ⟩ := hS.elim_finite_subcover U hU hcov
  refine ⟨Q.image Prod.fst, 1 / ((Q.sup Prod.snd : ℕ) + 1), by positivity, fun x hx hxc => ?_⟩
  set r := ‖others j x‖ with hr
  have h1 : ∀ i, i ≠ j → pos (r⁻¹ • others j x) i = r⁻¹ • pos x i := fun i hi => by
    rw [pos_smul, pos_others_of_ne hi]
  have h2 : r⁻¹ • others j x ∈ S := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hx.le, ← hr, inv_mul_cancel₀ hx.ne']
    · rw [h1 i hi, norm_smul, norm_inv, Real.norm_of_nonneg hx.le, inv_mul_eq_div,
        le_div_iff₀ hx]
      exact hxc i hi
  obtain ⟨q, hq, hqU⟩ := mem_iUnion₂.1 (hQ h2)
  refine ⟨q.1, Finset.mem_image_of_mem _ hq, fun i hi k => ?_⟩
  have h3 := mem_iInter₂.1 hqU i k hi
  rw [h1 i hi, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hx,
    inv_mul_eq_div, lt_div_iff₀ hx] at h3
  refine lt_of_le_of_lt ?_ h3
  gcongr
  exact Finset.le_sup (f := Prod.snd) hq

end MolecularGround
