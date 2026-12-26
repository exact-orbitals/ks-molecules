module

public import MolecularGround.Analysis.MultipolePolynomial
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Operators on series with values in a space of functions

Let `E` be a space of functions of `y`. An element of `A ⊗ E` is given by its values `Φ ψ ∈ A` on
the linear functionals `ψ` of `E`. Polynomials in `y` with coefficients in `A` act on such elements
(`polyAct`).
-/

@[expose] public noncomputable section

namespace MolecularGround

variable {A A' E : Type*} [CommRing A] [CommRing A']
  [AddCommGroup E] [Module ℂ E] (B : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] E →ₗ[ℂ] E)

/-- The product with a polynomial `p` in `y`. The map `B` is the multiplication of the functions in
`E` by polynomials. -/
def polyAct (p : MvPolynomial (Fin 3) A) (Φ : Module.Dual ℂ E → A) (ψ : Module.Dual ℂ E) : A :=
  ∑ m ∈ p.support, p.coeff m * Φ (ψ ∘ₗ B (MvPolynomial.monomial m 1))

variable {B}

theorem polyAct_eq_sum {p : MvPolynomial (Fin 3) A} {s : Finset (Fin 3 →₀ ℕ)}
    (hs : ∀ m ∉ s, p.coeff m = 0) (Φ : Module.Dual ℂ E → A) (ψ : Module.Dual ℂ E) :
    polyAct B p Φ ψ = ∑ m ∈ s, p.coeff m * Φ (ψ ∘ₗ B (MvPolynomial.monomial m 1)) :=
  Finset.sum_subset (fun m hm => by_contra fun h => MvPolynomial.mem_support_iff.1 hm (hs m h))
    fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

theorem polyAct_add (p q : MvPolynomial (Fin 3) A) (Φ : Module.Dual ℂ E → A)
    (ψ : Module.Dual ℂ E) : polyAct B (p + q) Φ ψ = polyAct B p Φ ψ + polyAct B q Φ ψ := by
  classical
  have h : ∀ r : MvPolynomial (Fin 3) A, r = p ∨ r = q ∨ r = p + q →
      ∀ m ∉ p.support ∪ q.support, r.coeff m = 0 := fun r hr m hm => by
    simp only [Finset.mem_union, not_or, MvPolynomial.notMem_support_iff] at hm
    rcases hr with rfl | rfl | rfl
    exacts [hm.1, hm.2, by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hm.1, hm.2, add_zero]]
  rw [polyAct_eq_sum (h _ (.inr (.inr rfl))), polyAct_eq_sum (h _ (.inl rfl)),
    polyAct_eq_sum (h _ (.inr (.inl rfl))), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

theorem polyAct_C_mul (c : A) (p : MvPolynomial (Fin 3) A) (Φ : Module.Dual ℂ E → A)
    (ψ : Module.Dual ℂ E) : polyAct B (MvPolynomial.C c * p) Φ ψ = c * polyAct B p Φ ψ := by
  rw [polyAct_eq_sum (s := p.support), polyAct, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_C_mul, mul_assoc]
  · exact fun m hm => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.1 hm, mul_zero]

/-- Additive maps that respect the multiplication by the coefficients respect the action. -/
theorem map_polyAct_map {A₀ : Type*} [CommRing A₀] {f : A →+ A'} {g : A₀ →+* A} {g' : A₀ →+* A'}
    (h : ∀ a b, f (g a * b) = g' a * f b) (p : MvPolynomial (Fin 3) A₀)
    (Φ : Module.Dual ℂ E → A) (ψ : Module.Dual ℂ E) :
    f (polyAct B (p.map g) Φ ψ) = polyAct B (p.map g') (fun ψ => f (Φ ψ)) ψ := by
  rw [polyAct_eq_sum (s := p.support), polyAct_eq_sum (s := p.support), map_sum]
  · exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_map, h, MvPolynomial.coeff_map]
  all_goals
    intro m hm
    rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.1 hm, map_zero]

theorem map_polyAct {f : A →+ A'} {g : A →+* A'} (h : ∀ a b, f (a * b) = g a * f b)
    (p : MvPolynomial (Fin 3) A) (Φ : Module.Dual ℂ E → A)
    (ψ : Module.Dual ℂ E) : f (polyAct B p Φ ψ) = polyAct B (p.map g) (fun ψ => f (Φ ψ)) ψ := by
  have h1 := map_polyAct_map (B := B) (g := RingHom.id A) h p Φ ψ
  rwa [MvPolynomial.map_id] at h1

/-- The product of a polynomial with complex coefficients and an element of `E`. -/
theorem polyAct_complex (p : MvPolynomial (Fin 3) ℂ) (v : E) (ψ : Module.Dual ℂ E) :
    polyAct B p (fun ψ => ψ v) ψ = ψ (B p v) := by
  conv_rhs => rw [p.as_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul]
  rfl

/-! ### The operators of the tags -/

section TagOp

variable [Algebra ℂ A] [Algebra ℂ A'] {ι : Type*} [Fintype ι]

variable (B) in
/-- The part of degree `-p`, for `p ≥ 1`, of the operator of the tags. `H h` is the multipole of
order `h`, `d a` are the derivatives in the coordinates `x a`, and `ν` is the rate divided by the
length of `x`. -/
def tagOp (H : ℕ → MvPolynomial (Fin 3) A) (d : ι → A → A) (ν : A) (x : ι → A) (p : ℕ)
    (Φ : Module.Dual ℂ E → A) (ψ : Module.Dual ℂ E) : A :=
  polyAct B (H (p - 1)) Φ ψ + (if p = 1 then ν * (∑ a, x a * d a (Φ ψ) +
    algebraMap ℂ A (((Fintype.card ι : ℂ) - 1) / 2) * Φ ψ) else 0) -
    if p = 2 then algebraMap ℂ A (1 / 2) * ∑ a, d a (d a (Φ ψ)) else 0

theorem map_tagOp {f : A →+ A'} {g : A →ₐ[ℂ] A'} (h : ∀ a b, f (a * b) = g a * f b)
    {d : ι → A → A} {d' : ι → A' → A'} (hd : ∀ a z, f (d a z) = d' a (f z))
    (H : ℕ → MvPolynomial (Fin 3) A) (ν : A) (x : ι → A) (p : ℕ) (Φ : Module.Dual ℂ E → A)
    (ψ : Module.Dual ℂ E) : f (tagOp B H d ν x p Φ ψ) =
      tagOp B (fun h => (H h).map (g : A →+* A')) d' (g ν) (fun a => g (x a)) p
        (fun ψ => f (Φ ψ)) ψ := by
  have h1 : f (polyAct B (H (p - 1)) Φ ψ) =
      polyAct B ((H (p - 1)).map (g : A →+* A')) (fun ψ => f (Φ ψ)) ψ := map_polyAct h _ _ _
  simp only [tagOp, map_sub, map_add, h1, apply_ite f, h, map_sum, hd, map_zero, AlgHom.commutes]

end TagOp

/-! ### Elements of `E` -/

/-- The functional `ψ ↦ ψ v` for an element `v` of `E`. -/
def IsVector (Θ : Module.Dual ℂ E → ℂ) : Prop := ∃ v, ∀ ψ, Θ ψ = ψ v

theorem IsVector.zero : IsVector (E := E) fun _ => 0 := ⟨0, fun ψ => (map_zero ψ).symm⟩

theorem IsVector.add {Θ Θ' : Module.Dual ℂ E → ℂ} (h : IsVector Θ) (h' : IsVector Θ') :
    IsVector fun ψ => Θ ψ + Θ' ψ := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := h, h'
  exact ⟨v + v', fun ψ => by simp only [hv, hv', map_add]⟩

theorem IsVector.mul_left {Θ : Module.Dual ℂ E → ℂ} (h : IsVector Θ) (c : ℂ) :
    IsVector fun ψ => c * Θ ψ := by
  obtain ⟨v, hv⟩ := h
  exact ⟨c • v, fun ψ => by simp only [hv, map_smul, smul_eq_mul]⟩

theorem IsVector.sum {γ : Type*} {Θ : γ → Module.Dual ℂ E → ℂ} (s : Finset γ)
    (h : ∀ i ∈ s, IsVector (Θ i)) : IsVector fun ψ => ∑ i ∈ s, Θ i ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsVector.polyAct {Θ : Module.Dual ℂ E → ℂ} (h : IsVector Θ) (p : MvPolynomial (Fin 3) ℂ) :
    IsVector (polyAct B p Θ) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨B p v, fun ψ => by rw [show Θ = fun ψ => ψ v from funext hv, polyAct_complex]⟩

/-- The operator of the tags at a point. -/
theorem IsVector.tagOp {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℂ A]
    (β : A →ₐ[ℂ] ℂ) (H : ℕ → MvPolynomial (Fin 3) A) (d : ι → A → A) (ν : A) (x : ι → A) (p : ℕ)
    {Φ : Module.Dual ℂ E → A} (h0 : IsVector fun ψ => β (Φ ψ))
    (h1 : ∀ a, IsVector fun ψ => β (d a (Φ ψ)))
    (h2 : ∀ a, IsVector fun ψ => β (d a (d a (Φ ψ)))) :
    IsVector fun ψ => β (tagOp B H d ν x p Φ ψ) := by
  have h3 : ∀ ψ, β (MolecularGround.polyAct B (H (p - 1)) Φ ψ) = MolecularGround.polyAct B
      ((H (p - 1)).map (β : A →+* ℂ)) (fun ψ => β (Φ ψ)) ψ := fun ψ =>
    map_polyAct (f := (β : A →+ ℂ)) (g := (β : A →+* ℂ)) (map_mul β) _ _ _
  have h4 := (h0.polyAct (B := B) ((H (p - 1)).map (β : A →+* ℂ))).add
    ((((IsVector.sum Finset.univ fun a _ => (h1 a).mul_left (β (x a))).add
      (h0.mul_left (((Fintype.card ι : ℂ) - 1) / 2))).mul_left (if p = 1 then β ν else 0)).add
        ((IsVector.sum Finset.univ fun a _ => h2 a).mul_left (if p = 2 then -(1 / 2) else 0)))
  obtain ⟨v, hv⟩ := h4
  refine ⟨v, fun ψ => Eq.trans ?_ (hv ψ)⟩
  simp only [MolecularGround.tagOp, map_sub, map_add, h3]
  split_ifs <;> simp only [map_mul, map_add, map_sum, AlgHom.commutes, map_zero, zero_mul,
    Algebra.algebraMap_self, RingHom.id_apply] <;> ring

end MolecularGround
