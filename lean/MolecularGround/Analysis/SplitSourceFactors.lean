module
public import MolecularGround.Analysis.Multipoles
open MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace IsSplit

variable {m q : ℕ} {C : Set (Config m)} {s : Config m → Config q → ℂ}

/-- Convert the exponential parametrization of homogeneity to the positive
dilation parametrization used by the cone source system. -/
lemma to_isSourceFactor {k : ℕ} (h : IsSplit C k s) : IsSourceFactor C k s := by
  classical
  obtain ⟨ν, hν, f, g, hf, hg, heq⟩ := h
  let e := Fintype.equivFin ν
  refine ⟨Fintype.card ν, f ∘ e.symm, g ∘ e.symm, fun j => ⟨(hf _).1, ?_⟩,
    fun j => hg _, fun X hX y => ?_⟩
  · intro t ht X hX
    have hh := (hf (e.symm j)).2 (Real.log t) X hX
    rw [Real.exp_log ht, Real.exp_nat_mul, Real.exp_log ht, smul_eq_mul] at hh
    exact hh
  · rw [heq X hX y]
    exact (Equiv.sum_comp e.symm (fun j => f j X • g j y)).symm

/-- A product of a real homogeneous smooth factor and a polynomially bounded
continuous factor satisfies the splitting condition. -/
lemma of_product {k : ℝ} (f : Config m → ℝ) (g : Config q → ℂ)
    (hf : ContDiffOn ℝ ∞ f C) (hh : HasDegree C f k)
    (hg : Continuous g) (hpoly : ∃ B : ℝ, ∃ p : ℕ, ∀ y, ‖g y‖ ≤ B*(1+‖y‖)^p) :
    IsSplit C k (fun X y => f X • g y) := by
  refine ⟨Unit, inferInstance, fun _ => f, fun _ => g, fun _ => ⟨hf,hh⟩,
    fun _ => ⟨hg,hpoly⟩,fun X _ y => by simp⟩

/-- Constant source terms are homogeneous of degree zero. -/
lemma constant (c : ℂ) : IsSplit (q:=q) C 0 (fun _ _ => c) := by
  have h1 : HasDegree C (fun _ : Config m => (1:ℝ)) 0 := by
    intro l X hX
    simp
  simpa using of_product (C:=C) (fun _ => (1:ℝ)) (fun _ : Config q => c)
    contDiffOn_const h1 continuous_const ⟨‖c‖,0,by simp⟩

end IsSplit
end MolecularGround

namespace MolecularGround
namespace IsSplit
variable {m q : ℕ} {C : Set (Config m)} {κ : ℝ} {s : Config m → Config q → ℂ}

/-- At a fixed tag position the separated coefficient is an ordinary
continuous function with a polynomial growth bound. -/
theorem fixed_polynomial_bound (h : IsSplit C κ s) {X : Config m} (hX : X∈C) :
    Continuous (s X) ∧ ∃ B≥0, ∃ p : ℕ, ∀ y, ‖s X y‖≤B*(1+‖y‖)^p := by
  classical
  obtain ⟨ν,hν,f,g,hf,hg,heq⟩ := h
  choose B p hB using fun j => (hg j).2
  let P : ℕ := Finset.univ.sup p
  let K : ℝ := ∑ j, |f j X| * |B j|
  have hEq : s X = fun y => ∑ j, f j X • g j y := funext (heq X hX)
  refine ⟨?_,K,?_,P,fun y => ?_⟩
  · rw [hEq]
    exact continuous_finsetSum _ (fun j _ => (hg j).1.const_smul (f j X))
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [hEq]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hpow : (1+‖y‖)^p j ≤ (1+‖y‖)^P :=
      pow_le_pow_right₀ (by linarith [norm_nonneg y]) (Finset.le_sup hj)
    exact (hB j y).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)))

end IsSplit
end MolecularGround

namespace MolecularGround
namespace IsSplit
variable {m q : ℕ} {C : Set (Config m)} {κ : ℝ}

lemma zero : IsSplit (q:=q) C κ (fun _ _ => 0) := by
  refine ⟨Fin 0,inferInstance,Fin.elim0,Fin.elim0,fun j=>Fin.elim0 j,
    fun j=>Fin.elim0 j,fun X _ y=>by simp⟩

end IsSplit
end MolecularGround
