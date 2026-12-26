module

public import MolecularGround.Analysis.LeavingRotations

/-!
# Interpolation for difference quotients along rotations

A rotation `T` acts on `L²` as a unitary operator, so `T - 1` commutes with its adjoint up to a
unitary factor. Hence the norms of the powers `(T - 1)ʲ u` are logarithmically convex in `j`
(`Division.eLpNorm_turnDiff_pow_le`): the first difference quotient is bounded by the function and a
high difference quotient.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- A logarithmically convex sequence. -/
lemma pow_le_of_logConvex {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (h : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) (k : ℕ) : a 1 ^ (k + 1) ≤ a 0 ^ k * a (k + 1) := by
  have h1 : ∀ j, a 1 * a j ≤ a 0 * a (j + 1) := fun j => by
    induction j with
    | zero => rw [mul_comm]
    | succ j ih =>
      rcases (ha (j + 1)).eq_or_lt with h2 | h2
      · rw [← h2, mul_zero]
        exact mul_nonneg (ha _) (ha _)
      · refine le_of_mul_le_mul_right ?_ h2
        calc a 1 * a (j + 1) * a (j + 1) = a 1 * a (j + 1) ^ 2 := by ring
          _ ≤ a 1 * (a j * a (j + 2)) := mul_le_mul_of_nonneg_left (h j) (ha 1)
          _ = (a 1 * a j) * a (j + 2) := by ring
          _ ≤ (a 0 * a (j + 1)) * a (j + 2) := mul_le_mul_of_nonneg_right ih (ha _)
          _ = a 0 * a (j + 1 + 1) * a (j + 1) := by ring
  induction k with
  | zero => simp
  | succ k ih =>
    calc a 1 ^ (k + 1 + 1) = a 1 * a 1 ^ (k + 1) := by ring
      _ ≤ a 1 * (a 0 ^ k * a (k + 1)) := mul_le_mul_of_nonneg_left ih (ha 1)
      _ = a 0 ^ k * (a 1 * a (k + 1)) := by ring
      _ ≤ a 0 ^ k * (a 0 * a (k + 1 + 1)) :=
        mul_le_mul_of_nonneg_left (h1 (k + 1)) (pow_nonneg (ha 0) k)
      _ = a 0 ^ (k + 1) * a (k + 1 + 1) := by ring

/-- For a unitary operator `T` with the inverse `S`, two steps with `T - 1`. -/
lemma sq_norm_sub_le_of_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T S : H →ₗᵢ[ℝ] H) (h : ∀ x, T (S x) = x) (x : H) :
    ‖T x - x‖ ^ 2 ≤ ‖x‖ * ‖T (T x - x) - (T x - x)‖ := by
  set y := T x - x with hy
  have h1 : ‖y‖ ^ 2 = ⟪x, S y - y⟫ := by
    have h2 : ⟪T x, y⟫ = ⟪x, S y⟫ := by
      conv_lhs => rw [← h y]
      exact T.inner_map_map _ _
    have h3 : ⟪y, y⟫ = ⟪T x, y⟫ - ⟪x, y⟫ := inner_sub_left _ _ _
    have h4 : ⟪x, S y - y⟫ = ⟪x, S y⟫ - ⟪x, y⟫ := inner_sub_right _ _ _
    rw [← real_inner_self_eq_norm_sq, h3, h4, h2]
  have h2 : ‖S y - y‖ = ‖T y - y‖ := by
    rw [← T.norm_map (S y - y), map_sub, h, norm_sub_rev]
  rw [h1, ← h2]
  exact real_inner_le_norm _ _

namespace Division

variable {n m q : ℕ} {e : Division n m q} {a b : Fin m × Fin 3} {hab : a ≠ b}

lemma memLp_turnDiff {W : ℝ → Config n → ℂ} {s : ℝ} (hW : MemLp (W s) 2 volume) :
    MemLp (e.turnDiff hab W s) 2 volume :=
  ((hW.comp_measurePreserving (e.measurePreserving_turn hab s)).sub hW).const_smul s⁻¹

/-- Three difference quotients in a row. -/
lemma sq_eLpNorm_turnDiff_le {W : ℝ → Config n → ℂ} {s : ℝ} (hW : MemLp (W s) 2 volume) :
    (eLpNorm (e.turnDiff hab W s) 2 volume).toReal ^ 2 ≤ (eLpNorm (W s) 2 volume).toReal *
      (eLpNorm (e.turnDiff hab (e.turnDiff hab W) s) 2 volume).toReal := by
  let T := Lp.compMeasurePreservingₗᵢ ℝ (E := ℂ) (p := 2) _ (e.measurePreserving_turn hab s)
  let S := Lp.compMeasurePreservingₗᵢ ℝ (E := ℂ) (p := 2) _ (e.measurePreserving_turn hab (-s))
  have hTS : ∀ x, T (S x) = x := fun x => by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (S x) (e.measurePreserving_turn hab s)
    have h2 := (e.measurePreserving_turn hab s).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving x (e.measurePreserving_turn hab (-s)))
    filter_upwards [h1, h2] with y h1 h2
    refine h1.trans (h2.trans ?_)
    simp only [Function.comp_apply, e.turn_turn, neg_add_cancel, e.turn_zero]
  have hT : ∀ {f : Config n → ℂ} (hf : MemLp f 2 volume) (hf' : MemLp (fun x => s⁻¹ •
      (f (e.turn hab s x) - f x)) 2 volume), hf'.toLp _ = s⁻¹ • (T (hf.toLp f) - hf.toLp f) :=
    fun hf hf' => rfl
  have h1 := memLp_turnDiff (e := e) (hab := hab) hW
  have h2 := memLp_turnDiff (e := e) (hab := hab) h1
  have e0 : (eLpNorm (W s) 2 volume).toReal = ‖hW.toLp _‖ := (Lp.norm_toLp _ hW).symm
  have e1 : (eLpNorm (e.turnDiff hab W s) 2 volume).toReal = ‖h1.toLp _‖ :=
    (Lp.norm_toLp _ h1).symm
  have e2 : (eLpNorm (e.turnDiff hab (e.turnDiff hab W) s) 2 volume).toReal = ‖h2.toLp _‖ :=
    (Lp.norm_toLp _ h2).symm
  rw [e0, e1, e2]
  have h3 : h1.toLp _ = s⁻¹ • (T (hW.toLp _) - hW.toLp _) := hT hW h1
  have h4 : h2.toLp _ = s⁻¹ • (T (h1.toLp _) - h1.toLp _) := hT h1 h2
  have h5 := sq_norm_sub_le_of_isometry T S hTS (hW.toLp _)
  rw [h4, h3, map_smul, ← smul_sub, norm_smul, norm_smul, norm_smul]
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖s⁻¹‖)
  calc _ = ‖s⁻¹‖ ^ 2 * ‖T (hW.toLp _) - hW.toLp _‖ ^ 2 := by ring
    _ ≤ _ := h6
    _ = _ := by ring

/-- **Interpolation.** The first difference quotient is bounded by the function and a high
difference quotient. -/
theorem eLpNorm_turnDiff_pow_le {u : Config n → ℂ} (hu : MemLp u 2 volume) (s : ℝ) (k : ℕ) :
    (eLpNorm (e.turnDiff hab (fun _ => u) s) 2 volume).toReal ^ (k + 1) ≤
      (eLpNorm u 2 volume).toReal ^ k *
        (eLpNorm ((e.turnDiff hab)^[k + 1] (fun _ => u) s) 2 volume).toReal := by
  have h1 : ∀ j, MemLp ((e.turnDiff hab)^[j] (fun _ => u) s) 2 volume := fun j => by
    induction j with
    | zero => exact hu
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact memLp_turnDiff ih
  refine pow_le_of_logConvex
    (a := fun j => (eLpNorm ((e.turnDiff hab)^[j] (fun _ => u) s) 2 volume).toReal)
    (fun j => ENNReal.toReal_nonneg) (fun j => ?_) k
  simp only [show j + 2 = (j + 1) + 1 from rfl, Function.iterate_succ_apply']
  exact sq_eLpNorm_turnDiff_le (h1 j)

end Division

end MolecularGround
