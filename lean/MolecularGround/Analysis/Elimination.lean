module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Complex.Basic

/-!
# Linear equations that depend on a parameter

A homogeneous system of linear equations with finitely many unknowns has coefficients that are
polynomials in `t`. For all but finitely many `t₀`, every solution at `t₀` is the value of a
solution that is polynomial in `t`.
-/

open Polynomial

@[expose] public section

namespace MolecularGround

/-- **Solutions with a parameter.** The number of equations may be infinite. -/
theorem exists_polynomial_solution {ι Ω : Type*} [Fintype ι] (e : Ω → ι → ℂ[X]) :
    ∃ Z : Finset ℂ, ∀ t ∉ Z, ∀ c₀ : ι → ℂ, (∀ ω, ∑ i, (e ω i).eval t * c₀ i = 0) →
      ∃ c : ι → ℂ[X], (∀ ω, ∑ i, e ω i * c i = 0) ∧ ∀ i, (c i).eval t = c₀ i := by
  classical
  obtain ⟨n, A, B, f, a, h⟩ :=
    (Submodule.span ℂ[X] (Set.range e)).smithNormalForm (Pi.basisFun ℂ[X] ι)
  have ha : ∀ k, a k ≠ 0 := fun k hk => B.ne_zero k (Subtype.ext (by rw [h, hk, zero_smul]; rfl))
  refine ⟨Finset.univ.biUnion fun k => (a k).roots.toFinset, fun t ht c₀ hc₀ => ?_⟩
  have hat : ∀ k, (a k).eval t ≠ 0 := fun k hk => ht (Finset.mem_biUnion.2
    ⟨k, Finset.mem_univ k, by rw [Multiset.mem_toFinset, mem_roots (ha k)]; exact hk⟩)
  -- the values of the basis vectors on `c₀`
  let v : (ι → ℂ[X]) → ℂ := fun x => ∑ i, (x i).eval t * c₀ i
  have hvs : ∀ (p : ℂ[X]) x, v (p • x) = p.eval t * v x := fun p x => by
    simp [v, Finset.mul_sum, mul_assoc]
  have hv : ∀ x ∈ Submodule.span ℂ[X] (Set.range e), v x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, rfl⟩ := hx
      exact hc₀ ω
    | zero => simp [v]
    | add x y _ _ hx hy =>
      have : v (x + y) = v x + v y := by simp [v, add_mul, Finset.sum_add_distrib]
      rw [this, hx, hy, add_zero]
    | smul p x _ hx => rw [hvs, hx, mul_zero]
  have hvA : ∀ k, v (A (f k)) = 0 := fun k => by
    have h1 := hv _ (B k).2
    rw [h, hvs] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hat k)
  let c : ι → ℂ[X] := fun j => ∑ i, A.repr (Pi.single j 1) i * C (v (A i))
  have hc : ∀ x : ι → ℂ[X], ∑ j, x j * c j = ∑ i, A.repr x i * C (v (A i)) := fun x => by
    have h1 : x = ∑ j, x j • (Pi.single j 1 : ι → ℂ[X]) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : ∀ i, A.repr x i = ∑ j, x j * A.repr (Pi.single j 1) i := fun i => by
      conv_lhs => rw [h1]
      simp
    simp only [c, h2, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  refine ⟨c, fun ω => ?_, fun j => ?_⟩
  · rw [hc]
    have h1 : ∀ x ∈ Submodule.span ℂ[X] (Set.range e),
        ∑ i, A.repr x i * C (v (A i)) = 0 := fun x hx => by
      obtain ⟨r, hr⟩ : ∃ r : Fin n → ℂ[X], x = ∑ k, r k • a k • A (f k) :=
        ⟨B.repr ⟨x, hx⟩, (congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)).symm.trans (by
          rw [Submodule.coe_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [Submodule.coe_smul, h])⟩
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hvA, C_0, mul_zero]
      · rw [hr]
        have h2 : ∀ k, (A.repr (A (f k))) i = 0 := fun k => by
          rw [A.repr_self, Finsupp.single_eq_of_ne fun h => hi ⟨k, h.symm⟩]
        have h3 : A.repr (∑ k, r k • a k • A (f k)) i = 0 := by
          rw [map_sum, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun k _ => by
            rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, h2, smul_zero,
              smul_zero]
        rw [h3, zero_mul]
    exact h1 _ (Submodule.subset_span ⟨ω, rfl⟩)
  · have h1 : v (Pi.single j 1) = c₀ j := by
      refine (Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)).trans (by simp)
      rw [Pi.single_eq_of_ne hi, eval_zero, zero_mul]
    have h2 : v (∑ i, A.repr (Pi.single j 1) i • A i) = ∑ i, (A.repr (Pi.single j 1) i).eval t *
        v (A i) := by
      simp only [← hvs]
      simp only [v, Finset.sum_apply, eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [A.sum_repr, h1] at h2
    rw [h2]
    simp [c, eval_finsetSum]

end MolecularGround
