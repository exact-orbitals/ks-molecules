module

public import MolecularGround.Analysis.PointSolution

/-!
# Series in `ε` and in the direction

A point far away is `(ϑ(η) + ε b(η)) / ε`, where `η` describes the direction and `ε` is small. In
these coordinates a series at a point becomes a series in `ε` and `η`. The variables are `none` for
`ε` and `some l` for `η l`.
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι S : Type*} [Fintype ι] [CommRing S] [Algebra ℂ S]

/-- Substitution commutes with a homomorphism of the coefficients. -/
theorem map_substHom {σ S' : Type*} [Fintype σ] [CommRing S'] [Algebra ℂ S'] (φ : S →+* S')
    (ξ : ι → MvPowerSeries σ S) (f : MvPowerSeries ι S) :
    map φ (substHom ξ f) = substHom (fun a => map φ (ξ a)) (map φ f) := by
  refine sub_eq_zero.1 (eq_zero_of_chain (D := fun a => pderiv a)
    (c := fun l a => pderiv l (map φ (ξ a)))
    (u := fun f => map φ (substHom ξ f) - substHom (fun a => map φ (ξ a)) (map φ f))
    (fun f => ?_) (fun l f => ?_) f)
  · rw [map_sub, constantCoeff_map, constantCoeff_substHom, constantCoeff_substHom,
      constantCoeff_map, sub_self]
  · simp only [map_sub, pderiv_map, pderiv_substHom, map_sum, map_mul, mul_sub,
      Finset.sum_sub_distrib]

theorem substHom_X {σ : Type*} [Fintype σ] {ξ : ι → MvPowerSeries σ S} {a : ι}
    (h : constantCoeff (ξ a) = 0) : substHom ξ (X a) = ξ a := by
  classical
  refine eq_of_pderiv_eq (fun l => ?_) (by rw [constantCoeff_substHom, constantCoeff_X, h])
  rw [pderiv_substHom, Finset.sum_eq_single a]
  · rw [pderiv_X_self, map_one, mul_one]
  · intro b _ hb
    rw [pderiv_X_of_ne hb.symm, map_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

theorem substHom_C {σ : Type*} [Fintype σ] {ξ : ι → MvPowerSeries σ S} (c : S) :
    substHom ξ (C c) = C c := by
  refine eq_of_pderiv_eq (fun l => ?_) (by rw [constantCoeff_substHom, constantCoeff_C,
    constantCoeff_C])
  simp only [pderiv_substHom, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

/-! ### Series in the direction alone -/

/-- The series in `η` as series in `ε` and `η`. -/
def constHom : MvPowerSeries ι S →+* MvPowerSeries (Option ι) S := substHom fun a => X (some a)

theorem pderiv_some_constHom (l : ι) (f : MvPowerSeries ι S) :
    pderiv (some l) (constHom f) = constHom (pderiv l f) := by
  classical
  rw [constHom, pderiv_substHom, Finset.sum_eq_single l]
  · rw [pderiv_X_self, one_mul]
  · intro a _ ha
    rw [pderiv_X_of_ne (fun h => ha (Option.some_injective _ h)), zero_mul]
  · exact fun h => absurd (Finset.mem_univ l) h

theorem pderiv_none_constHom (f : MvPowerSeries ι S) : pderiv none (constHom f) = 0 := by
  rw [constHom, pderiv_substHom]
  exact Finset.sum_eq_zero fun a _ => by rw [pderiv_X_of_ne (Option.some_ne_none a), zero_mul]

/-- The value at `ε = 0`. -/
def atZero : MvPowerSeries (Option ι) S →+* MvPowerSeries ι S :=
  substHom fun a => a.elim 0 X

theorem atZero_map {S' : Type*} [CommRing S'] [Algebra ℂ S'] (φ : S →+* S')
    (f : MvPowerSeries (Option ι) S) : atZero (map φ f) = map φ (atZero f) := by
  rw [atZero, atZero, map_substHom]
  congr 2
  funext a
  rcases a with _ | a
  exacts [(map_zero _).symm, (map_X _ _).symm]

theorem constantCoeff_atZero (f : MvPowerSeries (Option ι) S) :
    constantCoeff (atZero f) = constantCoeff f := constantCoeff_substHom _ _

theorem pderiv_atZero (l : ι) (f : MvPowerSeries (Option ι) S) :
    pderiv l (atZero f) = atZero (pderiv (some l) f) := by
  classical
  rw [atZero, pderiv_substHom, Fintype.sum_option, Finset.sum_eq_single l]
  · simp [pderiv_X_self]
  · intro a _ ha
    rw [Option.elim_some, pderiv_X_of_ne ha, zero_mul]
  · exact fun h => absurd (Finset.mem_univ l) h

theorem atZero_X : atZero (X none : MvPowerSeries (Option ι) S) = 0 :=
  substHom_X (ξ := fun a : Option ι => a.elim 0 X) (a := none) (map_zero _)

/-- A series is divisible by `ε` if and only if it vanishes at `ε = 0`. -/
theorem X_dvd_iff_atZero {f : MvPowerSeries (Option ι) S} : X none ∣ f ↔ atZero f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, atZero_X, zero_mul]
  · intro h
    refine X_dvd_iff.2 fun κ hκ => ?_
    induction κ using degree_induction generalizing f with
    | h0 => rw [coeff_zero_eq_constantCoeff_apply, ← constantCoeff_atZero, h, map_zero]
    | h κ l ih =>
      rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at hκ
      rcases l with _ | l
      · rw [Finsupp.single_eq_same] at hκ
        exact absurd hκ.2 one_ne_zero
      · rw [coeff_add_single, ih κ le_rfl (by rw [← pderiv_atZero, h, map_zero]) hκ.1, smul_zero]

theorem atZero_constHom (f : MvPowerSeries ι S) : atZero (constHom f) = f := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_chain (D := fun a => pderiv a) (c := fun l a => if a = l then 1
    else 0) (u := fun f => atZero (constHom f) - f) (fun f => ?_) (fun l f => ?_) f)
  · rw [map_sub, constantCoeff_atZero, constHom, constantCoeff_substHom, sub_self]
  · simp [pderiv_atZero, pderiv_some_constHom]

end MolecularGround
