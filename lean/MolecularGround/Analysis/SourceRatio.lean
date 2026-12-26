module

public import MolecularGround.Analysis.RaisedOrder
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The first two orders

If all words are zero at the origin, the order can be raised once (`WordsVanishBelow.one`). At the
next order the balance of the source is an equation `pα + qβ = 0` between power series: `p` and `q`
hold the coefficients of `η^{b+1}` and `η^b t` in the source, and `α` and `β` the leading
coefficients of `ξ^m η` and `ξ^m t` of a word. One more factor `ξ` turns `α` and `β` into their
derivatives, so also `pα' + qβ' = 0`. If `β ≠ 0`, then `q` is a multiple of `p`
(`WordsVanishBelow.exists_ratio`).
-/

open MeasureTheory Filter Topology Set Asymptotics PowerSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z b : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {u A S : R3 → ℂ} {cb : ℕ → ℝ}

/-! ## Two power series -/

/-- Power series whose Wronskian is zero are proportional. -/
lemma exists_eq_smul_of_wronskian {p q : ℂ⟦X⟧} (hp : p ≠ 0)
    (h : p * d⁄dX q = q * d⁄dX p) : ∃ c : ℂ, q = c • p := by
  set e := p.order.toNat
  have hpe : coeff e p ≠ 0 := coeff_order hp
  refine ⟨coeff e q / coeff e p, ?_⟩
  set u := q - (coeff e q / coeff e p) • p with hu
  have hue : coeff e u = 0 := by
    rw [hu, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpe, sub_self]
  have hw : p * d⁄dX u = u * d⁄dX p := by
    rw [hu, map_sub, Derivation.map_smul, mul_sub, h, sub_mul, smul_mul_assoc, mul_smul_comm]
  by_contra hne
  have hu0 : u ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  have hX : ∀ f : ℂ⟦X⟧, X * d⁄dX f = X ^ f.order.toNat *
      ((f.order.toNat : ℂ⟦X⟧) * f.divXPowOrder + X * d⁄dX f.divXPowOrder) := fun f => by
    conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := f)]
    rw [Derivation.leibniz, derivative_pow, derivative_X]
    rcases f.order.toNat with _ | n
    · simp
    · simp only [smul_eq_mul, Nat.add_sub_cancel, pow_succ]
      ring
  have h1 : X ^ p.order.toNat * X ^ u.order.toNat * (p.divXPowOrder *
      ((u.order.toNat : ℂ⟦X⟧) * u.divXPowOrder + X * d⁄dX u.divXPowOrder)) =
      X ^ p.order.toNat * X ^ u.order.toNat * (u.divXPowOrder *
      ((p.order.toNat : ℂ⟦X⟧) * p.divXPowOrder + X * d⁄dX p.divXPowOrder)) := by
    calc _ = (X ^ p.order.toNat * p.divXPowOrder) * (X ^ u.order.toNat *
          ((u.order.toNat : ℂ⟦X⟧) * u.divXPowOrder + X * d⁄dX u.divXPowOrder)) := by ring
      _ = X * (p * d⁄dX u) := by rw [← hX, X_pow_order_mul_divXPowOrder]; ring
      _ = X * (u * d⁄dX p) := by rw [hw]
      _ = (X ^ u.order.toNat * u.divXPowOrder) * (X ^ p.order.toNat *
          ((p.order.toNat : ℂ⟦X⟧) * p.divXPowOrder + X * d⁄dX p.divXPowOrder)) := by
        rw [← hX, X_pow_order_mul_divXPowOrder]; ring
      _ = _ := by ring
  have h2 := congrArg constantCoeff
    (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ X_ne_zero)) h1)
  have h3 : ∀ {f : ℂ⟦X⟧}, f ≠ 0 → constantCoeff f.divXPowOrder ≠ 0 := fun hf =>
    fun h0 => hf (constantCoeff_divXPowOrder_eq_zero_iff.1 h0)
  simp only [map_mul, map_add, map_natCast, constantCoeff_X, zero_mul, add_zero] at h2
  have h4 : (u.order.toNat : ℂ) = p.order.toNat :=
    mul_right_cancel₀ (mul_ne_zero (h3 hp) (h3 hu0)) (by linear_combination h2)
  have h5 : u.order.toNat = e := by exact_mod_cast h4
  exact coeff_order hu0 (h5 ▸ hue)

/-- Two equations with derivatives. -/
lemma exists_ratio_of_mul_add {p q α β : ℂ⟦X⟧} (hp : p ≠ 0) (hβ : β ≠ 0)
    (h : p * α + q * β = 0) (h' : p * d⁄dX α + q * d⁄dX β = 0) : ∃ c : ℂ, q = c • p := by
  refine exists_eq_smul_of_wronskian hp (mul_right_cancel₀ hβ ?_)
  have h1 := congrArg (d⁄dX) h
  rw [map_add, Derivation.leibniz, Derivation.leibniz, map_zero] at h1
  simp only [smul_eq_mul] at h1
  linear_combination p * h1 - p * h' - d⁄dX p * h

/-! ## The series of a word -/

/-- The factor `4^m m! (m+1)!`. -/
def momentScale (m : ℕ) : ℂ := 4 ^ m * m.factorial * (m + 1).factorial

lemma momentScale_ne_zero (m : ℕ) : momentScale m ≠ 0 := by
  unfold momentScale
  exact_mod_cast (by positivity : 4 ^ m * m.factorial * (m + 1).factorial ≠ 0)

lemma momentScale_succ (m : ℕ) : momentScale (m + 1) = 4 * (m + 1) * (m + 2) * momentScale m := by
  rw [momentScale, momentScale, Nat.factorial_succ (m + 1)]
  simp only [Nat.factorial_succ m]
  push_cast
  ring

/-- The leading coefficients of `ξ^m η`. -/
def etaSeries (𝓕 : Frame) (r : ℝ) (u : R3 → ℂ) : ℂ⟦X⟧ :=
  mk fun m => leadingMoment 𝓕 r (weight 1) u m 1 0 0 / momentScale m

/-- The leading coefficients of `ξ^m t`. -/
def tSeries (𝓕 : Frame) (r : ℝ) (u : R3 → ℂ) : ℂ⟦X⟧ :=
  mk fun m => leadingMoment 𝓕 r (weight 1) u m 0 1 0 / momentScale m

namespace IsLevelZero

variable (hV : HasMonomialExpansion 𝓕 r V v) (h : IsLevelZero mol 𝓕 r Z V (weight 1) b u)
include hV h

lemma leadingMoment_eta (i s : ℕ) : leadingMoment 𝓕 r (weight 1) u (i + s) (s + 1) 0 0 =
    momentScale (i + s) * ((s + 1) * coeff i (etaSeries 𝓕 r u)) := by
  induction s with
  | zero =>
    rw [etaSeries, coeff_mk]
    have := momentScale_ne_zero i
    simp only [add_zero, zero_add, Nat.cast_zero]
    field_simp
  | succ s ih =>
    have h1 := h.leadingMoment_step hV (isWeight_weight 1) (j := s + 1) (ε := 0) (n := 2)
      (s := s + 1) two_pos rfl (by ring) (i + s)
    have hs : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast s.succ_ne_zero
    rw [ih] at h1
    rw [← add_assoc, momentScale_succ]
    refine mul_left_cancel₀ hs ?_
    push_cast at h1 ⊢
    rw [h1]
    ring

lemma leadingMoment_t (i s : ℕ) : leadingMoment 𝓕 r (weight 1) u (i + s) s 1 0 =
    momentScale (i + s) * coeff i (tSeries 𝓕 r u) := by
  induction s with
  | zero =>
    rw [tSeries, coeff_mk]
    have := momentScale_ne_zero i
    simp only [add_zero]
    field_simp
  | succ s ih =>
    have h1 := h.leadingMoment_step hV (isWeight_weight 1) (j := s) (ε := 1) (n := 1)
      (s := s + 1) one_lt_two rfl (by ring) (i + s)
    have hs : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast s.succ_ne_zero
    rw [ih] at h1
    rw [← add_assoc, momentScale_succ]
    refine mul_left_cancel₀ hs ?_
    push_cast at h1 ⊢
    rw [h1]
    ring

end IsLevelZero

/-! ## The first two orders -/

/-- The coefficients of `η^{b+1}` in the source, times `b + 1`. -/
def slopeSeries (w : ℕ → ℕ → ℕ → ℂ) : ℂ⟦X⟧ := mk fun b => (b + 1) * w 0 (b + 1) 0

/-- The coefficients of `η^b t` in the source. -/
def slopeSeries' (w : ℕ → ℕ → ℕ → ℂ) : ℂ⟦X⟧ := mk fun b => w 0 b 1

namespace WordsVanishBelow

variable (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse) (hmol : 0 < mol.numNuclei)
  (hE : HasNucleusExpansion mol 𝓕 r V v S w cb) (hA : ∃ b < 0, IsInLevel mol b A)
include hC hO hR hmol hE hA

/-- **From the value at the origin to the first order.** -/
theorem one (h0 : ∀ G, IsWord mol 𝓕.ζ A G → G 0 = 0) :
    WordsVanishBelow mol 𝓕 r (weight 1) A := by
  have h : WordsVanishBelow mol 𝓕 r (weight 0) A := fun G _ i j k hk =>
    absurd hk (by unfold weight; split_ifs <;> omega)
  refine h.succ_of_reduced hE hA two_pos rfl fun G hG m j hj => ?_
  obtain rfl : j = 0 := by omega
  induction m generalizing G with
  | zero =>
    obtain ⟨b, -, h1⟩ := h.isLevelZero hE hA hG
    exact leadingMoment_zero_of_zero hE.expansion.pos h1.level (h0 G hG) rfl
  | succ m ih =>
    have h1 := h.closed hC hO hR hmol hE hA (isWeight_weight 0) hG (s := {(m, 0, 0)})
      (a := fun _ => 1) (by simp [weight]) (fun G hG => by simpa using ih G hG)
    simp only [Finset.sum_singleton, one_mul, div_eq_zero_iff] at h1
    refine h1.resolve_right ?_
    exact_mod_cast (by positivity : 2 * (m + 0 + 0 + 1) ≠ 0)

/-- The balance of the source at the second order. -/
lemma series_eq_zero (h : WordsVanishBelow mol 𝓕 r (weight 1) A) (hG : IsWord mol 𝓕.ζ A u) :
    slopeSeries w * etaSeries 𝓕 r u + slopeSeries' w * tSeries 𝓕 r u = 0 := by
  have hN := isWeight_weight 1
  obtain ⟨b, -, h1⟩ := h.isLevelZero hE hA hG
  ext m
  have h2 := h.balance hC hO hR hmol hE hA hN hG m two_pos (by decide)
    (K := 2 * m + 3 + 2) (by simp only [momentExponent, weight]; norm_num; omega)
  have h3 : ∀ b, ∑ d ∈ Finset.range (2 * m + 3 + 2), (if weight 1 (0 + d) + d = weight 1 0 then
      w 0 b d * leadingMoment 𝓕 r (weight 1) u m b (0 + d) 1 else 0) =
        (2 * m + 4) * (w 0 b 0 * leadingMoment 𝓕 r (weight 1) u m b 0 0 +
          w 0 b 1 * leadingMoment 𝓕 r (weight 1) u m b 1 0) := fun b => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · have h4 := fun k => h1.leadingMoment_succ hE.expansion hN m b k 0
      simp only [zero_add, add_zero] at h4 ⊢
      rw [h4, h4]
      simp only [momentExponent, weight]
      norm_num
      ring
    · intro d _
      refine ite_eq_right ?_
      simp only [weight]
      split_ifs <;> omega
  simp only [h3] at h2
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  have h5 := (mul_eq_zero.1 h2).resolve_left (by
    exact_mod_cast (by positivity : 2 * m + 4 ≠ 0))
  have hsub : ∀ {K}, m + 1 ≤ K → Finset.range (m + 1) ⊆ Finset.range K := fun hK =>
    Finset.range_subset_range.2 hK
  have h6 := Finset.sum_subset (hsub (by omega : m + 1 ≤ 2 * m + 3 + 1))
    (f := fun s => w 0 (s + 1) 0 * leadingMoment 𝓕 r (weight 1) u m (s + 1) 0 0) fun s _ hs => by
      rw [add_comm s 1, h1.leadingMoment_eq_zero_of_shift hE.expansion hN (ε := 0) two_pos rfl rfl
        s m (fun i hi => absurd (Finset.mem_range.2 (by omega)) hs), mul_zero]
  have h7 := Finset.sum_subset (hsub (by omega : m + 1 ≤ 2 * m + 3 + 2))
    (f := fun s => w 0 s 1 * leadingMoment 𝓕 r (weight 1) u m s 1 0) fun s _ hs => by
      rw [← zero_add s, h1.leadingMoment_eq_zero_of_shift hE.expansion hN (ε := 1) one_lt_two rfl
        rfl s m (fun i hi => absurd (Finset.mem_range.2 (by omega)) hs), mul_zero]
  rw [← h7, Finset.sum_range_succ', h1.leadingMoment_eq_zero hE.expansion hN (j := 0) (k := 0)
      (by decide), mul_zero, add_zero, ← h6] at h5
  rw [map_add, map_zero, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (mul_eq_zero.1 (Eq.trans ?_ h5)).resolve_left (momentScale_ne_zero m)
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun s hs => ?_) (Finset.sum_congr rfl fun s hs => ?_)
  · have h6 := h1.leadingMoment_eta hE.expansion (m - s) s
    rw [Nat.sub_add_cancel (by have := Finset.mem_range.1 hs; omega)] at h6
    rw [h6, slopeSeries, coeff_mk]
    ring
  · have h6 := h1.leadingMoment_t hE.expansion (m - s) s
    rw [Nat.sub_add_cancel (by have := Finset.mem_range.1 hs; omega)] at h6
    rw [h6, slopeSeries', coeff_mk]
    ring

/-- One more factor `ξ` in this balance. -/
lemma series_derivative_eq_zero (h : WordsVanishBelow mol 𝓕 r (weight 1) A)
    (hG : IsWord mol 𝓕.ζ A u) :
    slopeSeries w * d⁄dX (etaSeries 𝓕 r u) + slopeSeries' w * d⁄dX (tSeries 𝓕 r u) = 0 := by
  ext m
  have h1 := h.closed hC hO hR hmol hE hA (isWeight_weight 1) hG
    (s := Finset.range (m + 1) ×ˢ {(1, 0), (0, 1)})
    (a := fun x => coeff (m - x.1) (if x.2.1 = 1 then slopeSeries w else slopeSeries' w) /
      momentScale x.1) (fun x hx => by
        have h2 := (Finset.mem_product.1 hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h2 | h2 <;> rw [h2] <;> rfl) (fun G hG => by
      have h2 := congrArg (coeff m) (h.series_eq_zero hC hO hR hmol hE hA hG)
      rw [map_add, map_zero, mul_comm, mul_comm (slopeSeries' w), coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_add_distrib] at h2
      rw [← h2, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_pair (by simp)]
      simp only [etaSeries, tSeries, coeff_mk, ite_true, zero_ne_one, ite_false]
      ring)
  rw [map_add, map_zero, mul_comm, mul_comm (slopeSeries' w), coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_add_distrib]
  rw [Finset.sum_product] at h1
  refine (mul_eq_zero.1 (Eq.trans ?_ h1)).resolve_left (two_ne_zero (α := ℂ))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_pair (by simp)]
  have h3 := momentScale_ne_zero i
  have h4 : ((i : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : i + 2 ≠ 0)
  have h5 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : i + 1 ≠ 0)
  simp only [coeff_derivative, etaSeries, tSeries, coeff_mk, ite_true, zero_ne_one, ite_false,
    momentScale_succ, Nat.cast_zero, Nat.cast_one, add_zero]
  rw [show (i : ℂ) + 1 + 1 = i + 2 by ring]
  field_simp
  ring

/-- **The two parts of the source are proportional**, unless the coefficients of all `ξ^m t` are
zero. -/
theorem exists_ratio (h : WordsVanishBelow mol 𝓕 r (weight 1) A) (hG : IsWord mol 𝓕.ζ A u)
    {a : Fin mol.numNuclei} (ha : 𝓕.ξ (mol.position a) ≠ 0) {m : ℕ}
    (hm : leadingMoment 𝓕 r (weight 1) u m 0 1 0 ≠ 0) :
    ∃ c : ℂ, ∀ b, w 0 b 1 = c * ((b + 1) * w 0 (b + 1) 0) := by
  have hp : slopeSeries w ≠ 0 := fun h0 => by
    obtain ⟨s, hs⟩ := exists_slope_ne_zero hE ha 1
    have h1 := congrArg (coeff s) h0
    rw [slopeSeries, coeff_mk, map_zero, add_comm s 1] at h1
    exact (mul_ne_zero (by exact_mod_cast s.succ_ne_zero) hs) h1
  have hβ : tSeries 𝓕 r u ≠ 0 := fun h0 => by
    have h1 := congrArg (coeff m) h0
    rw [tSeries, coeff_mk, map_zero, div_eq_zero_iff] at h1
    exact h1.elim hm (momentScale_ne_zero m)
  obtain ⟨c, hc⟩ := exists_ratio_of_mul_add hp hβ (h.series_eq_zero hC hO hR hmol hE hA hG)
    (h.series_derivative_eq_zero hC hO hR hmol hE hA hG)
  exact ⟨c, fun b => by simpa [slopeSeries, slopeSeries'] using congrArg (coeff b) hc⟩

end WordsVanishBelow

end MolecularGround
