module

public import MolecularGround.Analysis.PartialDeriv

/-!
# Slowly varying functions

`Slow k w f` says that the functions `f p` and all their partial derivatives up to the order `k` are
at most a constant times `w p`, with one constant for all parameters `p`. Sums and products of such
functions are of this kind again. So bounds of higher derivatives follow by induction from formulas
for the first derivatives.
-/

open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι P : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {w w' f f' : P → EuclideanSpace ℝ ι → ℝ}

/-- The functions `f p` and their derivatives up to the order `k` are bounded by a constant times
`w p`. -/
def Slow : ℕ → (P → EuclideanSpace ℝ ι → ℝ) → (P → EuclideanSpace ℝ ι → ℝ) → Prop
  | 0, w, f => (∀ p, ContDiff ℝ ∞ (f p)) ∧ ∃ C, ∀ p x, |f p x| ≤ C * w p x
  | k + 1, w, f => ((∀ p, ContDiff ℝ ∞ (f p)) ∧ ∃ C, ∀ p x, |f p x| ≤ C * w p x) ∧
      ∀ i, Slow k w fun p => partialDeriv i (f p)

namespace Slow

lemma bound (h : Slow k w f) : (∀ p, ContDiff ℝ ∞ (f p)) ∧ ∃ C, ∀ p x, |f p x| ≤ C * w p x := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma smooth (h : Slow k w f) (p : P) : ContDiff ℝ ∞ (f p) := h.bound.1 p

lemma of_succ (h : Slow (k + 1) w f) : Slow k w f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

lemma mono (h : Slow k w f) (hw : ∃ C, 0 ≤ C ∧ ∀ p x, w p x ≤ C * w' p x)
    (h0 : ∀ p x, 0 ≤ w p x) : Slow k w' f := by
  have h1 : ∀ {f : P → EuclideanSpace ℝ ι → ℝ}, (∃ C, ∀ p x, |f p x| ≤ C * w p x) →
      ∃ C, ∀ p x, |f p x| ≤ C * w' p x := by
    rintro f ⟨C, hC⟩
    obtain ⟨C', hC', hw⟩ := hw
    refine ⟨|C| * C', fun p x => (hC p x).trans ?_⟩
    calc C * w p x ≤ |C| * w p x := mul_le_mul_of_nonneg_right (le_abs_self C) (h0 p x)
      _ ≤ |C| * (C' * w' p x) := mul_le_mul_of_nonneg_left (hw p x) (abs_nonneg C)
      _ = _ := by ring
  induction k generalizing f with
  | zero => exact ⟨h.1, h1 h.2⟩
  | succ k ih => exact ⟨⟨h.1.1, h1 h.1.2⟩, fun i => ih (h.2 i)⟩

lemma add (h : Slow k w f) (h' : Slow k w f') : Slow k w fun p x => f p x + f' p x := by
  have h1 : ∀ {f f' : P → EuclideanSpace ℝ ι → ℝ}, (∃ C, ∀ p x, |f p x| ≤ C * w p x) →
      (∃ C, ∀ p x, |f' p x| ≤ C * w p x) → ∃ C, ∀ p x, |f p x + f' p x| ≤ C * w p x := by
    rintro f f' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun p x => (abs_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (hC p x) (hC' p x)
  induction k generalizing f f' with
  | zero => exact ⟨fun p => (h.1 p).add (h'.1 p), h1 h.2 h'.2⟩
  | succ k ih =>
    refine ⟨⟨fun p => (h.1.1 p).add (h'.1.1 p), h1 h.1.2 h'.1.2⟩, fun i => ?_⟩
    have e : (fun p => partialDeriv i fun x => f p x + f' p x) =
        fun p x => partialDeriv i (f p) x + partialDeriv i (f' p) x := by
      ext p x
      exact partialDeriv_add ((h.smooth p).differentiable (by simp) x)
        ((h'.smooth p).differentiable (by simp) x) i
    rw [e]
    exact ih (h.2 i) (h'.2 i)

lemma zero : Slow k w fun _ _ => 0 := by
  have h1 : ∃ C, ∀ p x, |(0 : ℝ)| ≤ C * w p x := ⟨0, by simp⟩
  induction k with
  | zero => exact ⟨fun _ => contDiff_const, h1⟩
  | succ k ih =>
    refine ⟨⟨fun _ => contDiff_const, h1⟩, fun i => ?_⟩
    have e : (fun _ : P => partialDeriv i fun _ : EuclideanSpace ℝ ι => (0 : ℝ)) =
        fun _ _ => 0 := by
      ext p x
      simp [partialDeriv]
    rw [e]
    exact ih

/-- A bounded constant that depends on the parameter. -/
lemma const {c : P → ℝ} {C : ℝ} (hc : ∀ p, |c p| ≤ C) :
    Slow k (fun _ _ => 1) fun p (_ : EuclideanSpace ℝ ι) => c p := by
  have h1 : ∃ C, ∀ p (_ : EuclideanSpace ℝ ι), |c p| ≤ C * 1 := ⟨C, fun p _ => by simpa using hc p⟩
  cases k with
  | zero => exact ⟨fun _ => contDiff_const, h1⟩
  | succ k =>
    refine ⟨⟨fun _ => contDiff_const, h1⟩, fun i => ?_⟩
    have e : (fun p : P => partialDeriv i fun _ : EuclideanSpace ℝ ι => c p) = fun _ _ => 0 := by
      ext p x
      simp [partialDeriv]
    rw [e]
    exact zero

lemma mul (h : Slow k w f) (h' : Slow k w' f') :
    Slow k (fun p x => w p x * w' p x) fun p x => f p x * f' p x := by
  have h1 : ∀ {f f' : P → EuclideanSpace ℝ ι → ℝ}, (∃ C, ∀ p x, |f p x| ≤ C * w p x) →
      (∃ C, ∀ p x, |f' p x| ≤ C * w' p x) →
      ∃ C, ∀ p x, |f p x * f' p x| ≤ C * (w p x * w' p x) := by
    rintro f f' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C * C', fun p x => ?_⟩
    rw [abs_mul]
    calc _ ≤ C * w p x * (C' * w' p x) := mul_le_mul (hC p x) (hC' p x) (abs_nonneg _)
          ((abs_nonneg _).trans (hC p x))
      _ = _ := by ring
  induction k generalizing f f' with
  | zero => exact ⟨fun p => (h.1 p).mul (h'.1 p), h1 h.2 h'.2⟩
  | succ k ih =>
    refine ⟨⟨fun p => (h.1.1 p).mul (h'.1.1 p), h1 h.1.2 h'.1.2⟩, fun i => ?_⟩
    have e : (fun p => partialDeriv i fun x => f p x * f' p x) =
        fun p x => f p x * partialDeriv i (f' p) x + partialDeriv i (f p) x * f' p x := by
      ext p x
      exact partialDeriv_mul ((h.smooth p).differentiable (by simp) x)
        ((h'.smooth p).differentiable (by simp) x) i
    rw [e]
    exact (ih h.of_succ (h'.2 i)).add (ih (h.2 i) h'.of_succ)

/-- The product with a function of weight one. -/
lemma mul_one (h : Slow k w f) (h' : Slow k (fun _ _ => 1) f') :
    Slow k w fun p x => f p x * f' p x := by
  simpa only [_root_.mul_one] using h.mul h'

lemma one_mul (h : Slow k (fun _ _ => 1) f) (h' : Slow k w f') :
    Slow k w fun p x => f p x * f' p x := by
  simpa only [_root_.one_mul] using h.mul h'

lemma sub (h : Slow k w f) (h' : Slow k w f') : Slow k w fun p x => f p x - f' p x := by
  have h1 := h.add ((const (P := P) (c := fun _ => -1) (C := 1) (by simp)).one_mul h')
  simpa only [neg_mul, _root_.one_mul, ← sub_eq_add_neg] using h1

lemma sum {κ : Type*} {s : Finset κ} {f : κ → P → EuclideanSpace ℝ ι → ℝ}
    (h : ∀ j ∈ s, Slow k w (f j)) :
    Slow k w fun p x => ∑ j ∈ s, f j p x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- To go one order higher it is enough to know the derivatives. -/
lemma succ (h : Slow 0 w f) {f₁ : ι → P → EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ i p x, partialDeriv i (f p) x = f₁ i p x) (h1 : ∀ i, Slow k w (f₁ i)) :
    Slow (k + 1) w f :=
  ⟨h, fun i => by
    have e : (fun p => partialDeriv i (f p)) = f₁ i := by
      ext p x
      exact hf i p x
    rw [e]
    exact h1 i⟩

lemma ite {c : Prop} [Decidable c] (h : Slow k w f) :
    Slow k w fun p x => if c then f p x else 0 := by
  by_cases hc : c
  · simpa [hc] using h
  · simpa [hc] using zero

end Slow

end MolecularGround
