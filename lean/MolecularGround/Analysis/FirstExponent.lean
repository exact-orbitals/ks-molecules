module

public import MolecularGround.Analysis.FormalTaylor
public import MolecularGround.Analysis.LogSeries

/-!
# Series in `η` with Laurent series as coefficients

`StartsAt m F` says that all coefficients of `F` begin at the exponent `m` or later.
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι S : Type*} [CommRing S]

/-! ### Additive maps of the coefficients -/

/-- An additive map, applied to the coefficients. -/
def coeffMap {A A' : Type*} [Ring A] [Ring A'] (D : A →+ A') :
    MvPowerSeries ι A →+ MvPowerSeries ι A' where
  toFun f κ := D (coeff κ f)
  map_zero' := funext fun κ => by rw [map_zero, map_zero]; rfl
  map_add' f g := funext fun κ => by rw [map_add, map_add]; rfl

theorem coeff_coeffMap {A A' : Type*} [Ring A] [Ring A'] (D : A →+ A') (f : MvPowerSeries ι A)
    (κ : ι →₀ ℕ) : coeff κ (coeffMap D f) = D (coeff κ f) := rfl

theorem mul_natCast_add_one {A : Type*} [CommRing A] (a : A) (n : ℕ) :
    a * ((n : A) + 1) = (n + 1) • a := by
  rw [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]

theorem pderiv_coeffMap {A A' : Type*} [CommRing A] [CommRing A'] (D : A →+ A')
    (f : MvPowerSeries ι A) (l : ι) : pderiv l (coeffMap D f) = coeffMap D (pderiv l f) := by
  ext κ : 1
  rw [coeff_coeffMap, coeff_pderiv, coeff_pderiv, coeff_coeffMap, mul_natCast_add_one,
    mul_natCast_add_one, map_nsmul]

/-! ### The first exponent -/

/-- All coefficients begin at `εᵐ` or later. -/
def StartsAt (m : ℤ) (F : MvPowerSeries ι S⸨X⸩) : Prop :=
  ∀ κ, ∀ k < m, (coeff κ F).coeff k = 0

theorem coeff_mul_of_lt {f g : S⸨X⸩} {i j k : ℤ} (hf : ∀ k < i, f.coeff k = 0)
    (hg : ∀ k < j, g.coeff k = 0) (hk : k < i + j) : (f * g).coeff k = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have h := (Finset.mem_antidiagonal.1 hx).2.2
  rcases lt_or_ge x.1 i with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem coeff_mul_first {f g : S⸨X⸩} {i j : ℤ} (hf : ∀ k < i, f.coeff k = 0)
    (hg : ∀ k < j, g.coeff k = 0) : (f * g).coeff (i + j) = f.coeff i * g.coeff j := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (i, j) (fun x hx hx' => ?_) fun h => ?_
  · have h := (Finset.mem_antidiagonal.1 hx).2.2
    rcases lt_or_ge x.1 i with h1 | h1
    · rw [hf _ h1, zero_mul]
    · rcases lt_or_ge x.2 j with h2 | h2
      · rw [hg _ h2, mul_zero]
      · exact absurd (Prod.ext (by change x.1 = i; omega) (by change x.2 = j; omega)) hx'
  · by_contra h1
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1, rfl⟩)

namespace StartsAt

variable {f F G : MvPowerSeries ι S⸨X⸩} {i j m : ℤ}

theorem zero : StartsAt m (0 : MvPowerSeries ι S⸨X⸩) := fun κ k _ => by
  rw [map_zero, HahnSeries.coeff_zero]

theorem mono (h : StartsAt j F) (hij : i ≤ j) : StartsAt i F := fun κ k hk =>
  h κ k (hk.trans_le hij)

theorem add (hF : StartsAt m F) (hG : StartsAt m G) : StartsAt m (F + G) := fun κ k hk => by
  rw [map_add, HahnSeries.coeff_add, hF κ k hk, hG κ k hk, add_zero]

theorem neg (hF : StartsAt m F) : StartsAt m (-F) := fun κ k hk => by
  rw [map_neg, HahnSeries.coeff_neg, hF κ k hk, neg_zero]

theorem sub (hF : StartsAt m F) (hG : StartsAt m G) : StartsAt m (F - G) :=
  sub_eq_add_neg F G ▸ hF.add hG.neg

theorem sum {γ : Type*} {s : Finset γ} {F : γ → MvPowerSeries ι S⸨X⸩}
    (h : ∀ x ∈ s, StartsAt m (F x)) : StartsAt m (∑ x ∈ s, F x) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem mul (hf : StartsAt i f) (hF : StartsAt j F) : StartsAt (i + j) (f * F) := by
  classical
  intro κ k hk
  rw [coeff_mul, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun x _ => coeff_mul_of_lt (hf x.1) (hF x.2) hk

theorem coeff_mul_first [DecidableEq ι] (hf : StartsAt i f) (hF : StartsAt j F) (κ : ι →₀ ℕ) :
    (coeff κ (f * F)).coeff (i + j) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal κ,
        (coeff x.1 f).coeff i * (coeff x.2 F).coeff j := by
  rw [coeff_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun x _ => MolecularGround.coeff_mul_first (hf x.1) (hF x.2)

theorem pderiv (hF : StartsAt m F) (l : ι) : StartsAt m (MvPowerSeries.pderiv l F) :=
  fun κ k hk => by
    rw [coeff_pderiv, mul_natCast_add_one, HahnSeries.coeff_nsmul, Pi.smul_apply, hF _ k hk,
      smul_zero]

theorem eq_zero (h : ∀ m, StartsAt m F) : F = 0 := by
  ext κ : 1
  ext k
  exact (h (k + 1) κ k (lt_add_one k)).trans (HahnSeries.coeff_zero).symm

end StartsAt

end MolecularGround
