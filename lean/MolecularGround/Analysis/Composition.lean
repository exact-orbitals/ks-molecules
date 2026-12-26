module

public import MolecularGround.Analysis.FormalTaylor
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel

/-!
# Composition with formal series

Let `D a` be commuting derivations of a ring `T` and `β` a homomorphism of `T` to `S`. For series
`ξ a` in the variables `η` with coefficients in `S` there is a homomorphism `compHom` of `T` to the
series in `η` with the constant coefficient `β` that satisfies the chain rule. If `T` is a ring of
functions, `D a` its partial derivatives and `β` the value at a point, this is the Taylor series of
the composition with a curve or a surface through this point.
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {σ ι T S : Type*} [CommRing T] [CommRing S] [Algebra ℂ S]

/-! ### Uniqueness for the chain rule -/

omit [CommRing T] in
/-- Series that satisfy a chain rule and have no constant coefficients are zero. -/
theorem eq_zero_of_chain [Fintype ι]
    {D : ι → T → T} {c : σ → ι → MvPowerSeries σ S} {u : T → MvPowerSeries σ S}
    (h0 : ∀ f, constantCoeff (u f) = 0)
    (h : ∀ l f, pderiv l (u f) = ∑ a, c l a * u (D a f)) (f : T) : u f = 0 := by
  let N : Submodule (MvPowerSeries σ S) (MvPowerSeries σ S) := Submodule.span _ (Set.range u)
  have h3 : ∀ v ∈ N, constantCoeff v = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨f, rfl⟩ := hv; exact h0 f
    | zero => exact map_zero _
    | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
    | smul c v _ hv => rw [smul_eq_mul, map_mul, hv, mul_zero]
  have h4 : ∀ v ∈ N, ∀ l, pderiv l v ∈ N := fun v hv l => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f, rfl⟩ := hv
      rw [h]
      exact N.sum_mem fun a _ => N.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [map_zero]; exact N.zero_mem
    | add v w _ _ hv hw => rw [map_add]; exact N.add_mem hv hw
    | smul c v h5 hv =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]
      exact N.add_mem (N.smul_mem c hv) (N.smul_mem _ h5)
  exact eq_zero_of_pderiv_mem (N := (N : Set (MvPowerSeries σ S))) h3 h4
    (Submodule.subset_span ⟨f, rfl⟩)

/-! ### Substitution -/

/-- The derivations `p l + ∑ₐ c l a q a` commute. -/
theorem commute_of_leibniz [Fintype ι] {Q : Type*} [CommRing Q] {p : σ → Q →+ Q} {q : ι → Q →+ Q}
    {c : σ → ι → Q} (hp : ∀ l f g, p l (f * g) = p l f * g + f * p l g)
    (hq : ∀ a f g, q a (f * g) = q a f * g + f * q a g) (hc : ∀ a l b, q a (c l b) = 0)
    (hpq : ∀ l a f, p l (q a f) = q a (p l f)) (hpp : ∀ l l' f, p l (p l' f) = p l' (p l f))
    (hqq : ∀ a b f, q a (q b f) = q b (q a f)) (hpc : ∀ l l' a, p l (c l' a) = p l' (c l a))
    (l l' : σ) (f : Q) :
    p l (p l' f + ∑ a, c l' a * q a f) + ∑ a, c l a * q a (p l' f + ∑ b, c l' b * q b f) =
      p l' (p l f + ∑ a, c l a * q a f) + ∑ a, c l' a * q a (p l f + ∑ b, c l b * q b f) := by
  have h : ∀ l l', p l (p l' f + ∑ a, c l' a * q a f) +
      ∑ a, c l a * q a (p l' f + ∑ b, c l' b * q b f) = p l (p l' f) + ∑ a, p l (c l' a) * q a f +
        (∑ a, c l' a * q a (p l f) + ∑ a, c l a * q a (p l' f)) +
        ∑ a, ∑ b, c l a * (c l' b * q a (q b f)) := fun l l' => by
    simp only [map_add, map_sum, hp, hq, hc, hpq, zero_mul, zero_add, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    abel
  rw [h, h, hpp, add_comm (∑ a, c l' a * _), Finset.sum_comm (f := fun a b => c l a * _)]
  simp only [hpc l l', hqq, mul_left_comm (c l _)]

section Substitution

/-- The derivative `∂/∂u_a` of the coefficients. -/
def innerDeriv (a : ι) :
    MvPowerSeries σ (MvPowerSeries ι S) →ₗ[ℂ] MvPowerSeries σ (MvPowerSeries ι S) :=
  mapCoeff ((pderiv a).toLinearMap.restrictScalars ℂ)

theorem innerDeriv_mul (a : ι) (f g : MvPowerSeries σ (MvPowerSeries ι S)) :
    innerDeriv a (f * g) = innerDeriv a f * g + f * innerDeriv a g :=
  mapCoeff_mul (fun f g => by
    change pderiv a (f * g) = pderiv a f * g + f * pderiv a g
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring) f g

theorem innerDeriv_map (a : ι) (f : MvPowerSeries σ S) :
    innerDeriv a (map C f : MvPowerSeries σ (MvPowerSeries ι S)) = 0 := by
  ext κ : 1
  exact (congrArg (pderiv a) (coeff_map _ _ _)).trans pderiv_C

theorem pderiv_innerDeriv (l : σ) (a : ι) (f : MvPowerSeries σ (MvPowerSeries ι S)) :
    pderiv l (innerDeriv a f) = innerDeriv a (pderiv l f) :=
  pderiv_mapCoeff _ f l

variable [Fintype ι] (ξ : ι → MvPowerSeries σ S)

/-- The derivation `∂/∂η_l + ∑ₐ ∂ξₐ/∂η_l ∂/∂uₐ` of the series in `η` and `u`. -/
def compDeriv (l : σ) : AddMonoid.End (MvPowerSeries σ (MvPowerSeries ι S)) where
  toFun f := pderiv l f + ∑ a, map C (pderiv l (ξ a)) * innerDeriv a f
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel

theorem compDeriv_apply (l : σ) (f : MvPowerSeries σ (MvPowerSeries ι S)) :
    compDeriv ξ l f = pderiv l f + ∑ a, map C (pderiv l (ξ a)) * innerDeriv a f := rfl

theorem compDeriv_mul (l : σ) (f g : MvPowerSeries σ (MvPowerSeries ι S)) :
    compDeriv ξ l (f * g) = compDeriv ξ l f * g + f * compDeriv ξ l g := by
  simp only [compDeriv_apply, innerDeriv_mul, Derivation.leibniz, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => (mul_assoc _ (innerDeriv a f) g).symm,
    Finset.sum_congr rfl fun a _ => mul_left_comm (map C (pderiv l (ξ a))) f (innerDeriv a g)]
  ring

theorem pderiv_comm {R : Type*} [CommRing R] (l l' : σ) (g : MvPowerSeries σ R) :
    pderiv l (pderiv l' g) = pderiv l' (pderiv l g) := by
  classical
  ext κ
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
  by_cases h : l = l'
  · rw [h]
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne' h, add_zero]
    ring

theorem commute_compDeriv (l l' : σ) : Commute (compDeriv ξ l) (compDeriv ξ l') := by
  let p : σ → MvPowerSeries σ (MvPowerSeries ι S) →+ MvPowerSeries σ (MvPowerSeries ι S) :=
    fun l => (pderiv l).toLinearMap.toAddMonoidHom
  let q : ι → MvPowerSeries σ (MvPowerSeries ι S) →+ MvPowerSeries σ (MvPowerSeries ι S) :=
    fun a => (innerDeriv a).toAddMonoidHom
  have h1 : ∀ l f g, p l (f * g) = p l f * g + f * p l g := fun l f g => by
    refine ((pderiv l).leibniz f g).trans ?_
    rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]
    rfl
  have h2 : ∀ a f g, q a (f * g) = q a f * g + f * q a g := fun a => innerDeriv_mul a
  have h3 : ∀ a l b, q a (map C (pderiv l (ξ b))) = 0 := fun a l b => innerDeriv_map a _
  have h4 : ∀ l a f, p l (q a f) = q a (p l f) := fun l a f => pderiv_innerDeriv l a f
  have h5 : ∀ l l' f, p l (p l' f) = p l' (p l f) := fun l l' f => pderiv_comm l l' f
  have h6 : ∀ a b f, q a (q b f) = q b (q a f) := fun a b f =>
    MvPowerSeries.ext fun κ => pderiv_comm a b (coeff κ f)
  have h7 : ∀ l l' a, p l (map C (pderiv l' (ξ a))) = p l' (map C (pderiv l (ξ a))) :=
    fun l l' a => (pderiv_map _ _ _).trans
      ((congrArg _ (pderiv_comm _ _ _)).trans (pderiv_map _ _ _).symm)
  exact AddMonoidHom.ext fun f => commute_of_leibniz h1 h2 h3 h4 h5 h6 h7 l l' f

variable [Fintype σ]

/-- The homomorphism of `S⟦u⟧` to `S⟦η⟧` that replaces `u a` by `ξ a - ξ a 0`. -/
def substHom : MvPowerSeries ι S →+* MvPowerSeries σ S :=
  (taylorHom (D := compDeriv ξ) (commute_compDeriv ξ)
    ((constantCoeff (σ := ι) (R := S)).comp constantCoeff) (compDeriv_mul ξ)).comp C

theorem constantCoeff_substHom (f : MvPowerSeries ι S) :
    constantCoeff (substHom ξ f) = constantCoeff f := by
  rw [substHom, RingHom.comp_apply, constantCoeff_taylorHom, RingHom.comp_apply, constantCoeff_C]

theorem pderiv_substHom (l : σ) (f : MvPowerSeries ι S) :
    pderiv l (substHom ξ f) = ∑ a, pderiv l (ξ a) * substHom ξ (pderiv a f) := by
  let τ := taylorHom (D := compDeriv ξ) (commute_compDeriv ξ)
    ((constantCoeff (σ := ι) (R := S)).comp constantCoeff) (compDeriv_mul ξ)
  -- series in `η` alone do not change
  have h1 : ∀ (l : σ) (g : MvPowerSeries σ S), compDeriv ξ l (map C g) = map C (pderiv l g) :=
    fun l g => by simp only [compDeriv_apply, innerDeriv_map, mul_zero, Finset.sum_const_zero,
      add_zero, pderiv_map]
  have h2 : ∀ g : MvPowerSeries σ S, τ (map C g) = g := fun g => sub_eq_zero.1
    (eq_zero_of_pderiv_mem (N := Set.range fun g => τ (map C g) - g)
      (by
        rintro _ ⟨g, rfl⟩
        rw [map_sub, constantCoeff_taylorHom]
        simp) (by
        rintro _ ⟨g, rfl⟩ l
        exact ⟨pderiv l g, by rw [map_sub, pderiv_taylorHom, h1]⟩) ⟨g, rfl⟩)
  have h3 : compDeriv ξ l (C f) = ∑ a, map C (pderiv l (ξ a)) * C (pderiv a f) := by
    rw [compDeriv_apply, pderiv_C, zero_add]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    classical
    ext κ : 1
    refine (congrArg (pderiv a) (coeff_C κ f)).trans ((coeff_C κ _).trans ?_).symm
    split_ifs
    exacts [rfl, (map_zero _).symm]
  change pderiv l (τ (C f)) = ∑ a, pderiv l (ξ a) * τ (C (pderiv a f))
  rw [pderiv_taylorHom, h3, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul, h2]

variable {ξ}

/-- A derivation of the coefficients that does not see `ξ` commutes with the substitution. -/
theorem mapCoeff_substHom (δ : Derivation ℂ S S)
    {ξ : ι → MvPowerSeries σ S} (hξ : ∀ a, mapCoeff δ.toLinearMap (ξ a) = 0)
    (f : MvPowerSeries ι S) :
    mapCoeff δ.toLinearMap (substHom ξ f) = substHom ξ (mapCoeff δ.toLinearMap f) := by
  refine sub_eq_zero.1 (eq_zero_of_chain (D := fun a => pderiv a)
    (c := fun l a => pderiv l (ξ a)) (u := fun f => mapCoeff δ.toLinearMap (substHom ξ f) -
      substHom ξ (mapCoeff δ.toLinearMap f)) (fun f => ?_) (fun l f => ?_) f)
  · rw [map_sub, constantCoeff_mapCoeff, constantCoeff_substHom, constantCoeff_substHom,
      constantCoeff_mapCoeff, sub_self]
  · have h1 : ∀ a, mapCoeff δ.toLinearMap (pderiv l (ξ a)) = 0 := fun a => by
      rw [← pderiv_mapCoeff, hξ, map_zero]
    simp only [map_sub, pderiv_mapCoeff, pderiv_substHom, map_sum, mapCoeff_mul
      (toLinearMap_mul δ), h1, zero_mul, zero_add, mul_sub, Finset.sum_sub_distrib]

end Substitution

/-! ### Composition -/

section Composition

variable [Fintype σ] [Fintype ι] {D : ι → AddMonoid.End T} (hD : ∀ a b, Commute (D a) (D b))
  (hm : ∀ a f g, D a (f * g) = D a f * g + f * D a g) (β : T →+* S) (ξ : ι → MvPowerSeries σ S)

/-- **Composition** with the series `ξ`. -/
def compHom : T →+* MvPowerSeries σ S := (substHom ξ).comp (taylorHom hD β hm)

variable {hD hm β ξ}

theorem constantCoeff_compHom (f : T) : constantCoeff (compHom hD hm β ξ f) = β f := by
  rw [compHom, RingHom.comp_apply, constantCoeff_substHom, constantCoeff_taylorHom]

/-- The chain rule. -/
theorem pderiv_compHom (f : T) (l : σ) :
    pderiv l (compHom hD hm β ξ f) = ∑ a, pderiv l (ξ a) * compHom hD hm β ξ (D a f) := by
  simp only [compHom, RingHom.comp_apply, pderiv_substHom, pderiv_taylorHom]

end Composition

/-! ### The exponential function -/

/-- The exponential function `v = e^u` of a series, up to a constant factor. -/
theorem exists_exp [Fintype σ] (u : MvPowerSeries σ S) (c : S) :
    ∃ v : MvPowerSeries σ S, constantCoeff v = c ∧ ∀ l, pderiv l v = pderiv l u * v := by
  let d : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ) := PowerSeries.derivative
  let D : Unit → AddMonoid.End (PowerSeries ℂ) := fun _ => d.toLinearMap.toAddMonoidHom
  let e := compHom (D := D) (fun _ _ => rfl) (fun _ f g => (d.leibniz f g).trans (by
    rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]; rfl))
    ((algebraMap ℂ S).comp (PowerSeries.constantCoeff (R := ℂ))) (fun _ => u)
  have h0 : constantCoeff (e (PowerSeries.exp ℂ)) = 1 := (constantCoeff_compHom _).trans (by
    rw [RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one])
  have h : ∀ l, pderiv l (e (PowerSeries.exp ℂ)) = pderiv l u * e (PowerSeries.exp ℂ) := fun l => by
    refine (pderiv_compHom _ l).trans ?_
    rw [Fintype.sum_unique, show D default (PowerSeries.exp ℂ) = PowerSeries.exp ℂ from
      PowerSeries.derivative_exp ℂ]
  refine ⟨C c * e (PowerSeries.exp ℂ), ?_, fun l => ?_⟩
  · rw [map_mul, constantCoeff_C, h0, mul_one]
  · rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, h, mul_left_comm]

/-- The exponential function for a derivation of the coefficients. -/
theorem mapCoeff_exp {δ : S →ₗ[ℂ] S} (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    {u v : MvPowerSeries σ S} (h : ∀ l, pderiv l v = pderiv l u * v)
    (h0 : δ (constantCoeff v) = δ (constantCoeff u) * constantCoeff v) :
    mapCoeff δ v = mapCoeff δ u * v := by
  refine sub_eq_zero.1 (eq_zero_of_pderiv_eq_mul (s := fun l => pderiv l u) (fun l => ?_) ?_)
  · rw [map_sub, pderiv_mapCoeff, Derivation.leibniz, pderiv_mapCoeff, h, mapCoeff_mul hδ,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_sub, map_mul]
    exact sub_eq_zero.2 h0

end MolecularGround
