module

public import MolecularGround.Analysis.RelativeRadial
public import MolecularGround.Analysis.GradientIdentity

/-!
# Removal of the poles of the potential

Let `Δw = (∑ₚ -2 κₚ sₚ / |yₚ|) w + O(|w| + |∇w|)`, with poles at the zeros of finitely many relative
positions `yₚ`. The product of `w` with the factors `cusp κₚ` solves an equation without poles
(`HasH2Laplacian.exists_remove_poles`).

If `|Δw| ≤ C (|w| + |∇w|)`, then the integral of `|∇w|²` over the configurations with `|y| < r` is
at most `B r³`, for every relative position `y` and with one constant for all centers
(`HasH2Laplacian.exists_integral_ball_gradient_le`). The proof tests the equation with the
gradient, with the weight `(|y|² + r²)^(-1/2)`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {w : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}
  {l : EuclideanSpace ℝ ι → F} {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {σ : Fin 3 → ι} {c : R3} {s : ℝ}

/-- **The product with one factor.** -/
theorem HasH2Laplacian.cusp_smul (h : HasH2Laplacian w g l) (hσ : IsRelative ℓ σ)
    (hs : HasRate ℓ s) (c : R3) (κ : ℝ) :
    HasH2Laplacian (fun x => cusp κ ℓ c 0 x • w x)
      (fun q x => cusp κ ℓ c 0 x • g q x + cuspGrad κ ℓ c 0 q x • w x)
      fun x => cusp κ ℓ c 0 x • l x + (2 : ℝ) • ∑ q, cuspGrad κ ℓ c 0 q x • g q x +
        cuspLaplacian κ s ℓ c 0 x • w x := by
  have hH := h.hasH1Gradient
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have m0 : ∀ k, Continuous (cusp κ ℓ c (ε k)) := fun k => (contDiff_cusp (hε k)).continuous
  have m1 : ∀ k q, Continuous (cuspGrad κ ℓ c (ε k) q) := fun k q => by
    have := (contDiff_partialDeriv (contDiff_cusp (κ := κ) (ℓ := ℓ) (c := c) (hε k)) q).continuous
    exact this.congr (partialDeriv_cusp (hε k) q)
  have m2 : ∀ k, Continuous (cuspLaplacian κ s ℓ c (ε k)) := fun k =>
    (contDiff_laplacian (contDiff_cusp (κ := κ) (ℓ := ℓ) (c := c) (hε k))).continuous.congr
      (laplacian_cusp hs (hε k))
  -- The limit of the factor and its derivatives, away from the pole.
  have t : ∀ x, Tendsto (fun k => softLen ℓ c (ε k) x) atTop (𝓝 (softLen ℓ c 0 x)) := fun x => by
    have h1 : Continuous fun e : ℝ => softLen ℓ c e x := by unfold softLen; fun_prop
    exact (h1.tendsto 0).comp hε0
  have te : ∀ x, Tendsto (fun k => Real.exp (-softLen ℓ c (ε k) x)) atTop
      (𝓝 (Real.exp (-softLen ℓ c 0 x))) := fun x => (t x).neg.rexp
  have ti : ∀ x, ℓ x - c ≠ 0 → Tendsto (fun k => (softLen ℓ c (ε k) x)⁻¹) atTop
      (𝓝 (softLen ℓ c 0 x)⁻¹) := fun x hx =>
    (t x).inv₀ (by rw [softLen_zero]; exact norm_ne_zero_iff.2 hx)
  have t0 : ∀ x, Tendsto (fun k => cusp κ ℓ c (ε k) x) atTop (𝓝 (cusp κ ℓ c 0 x)) := fun x =>
    (((te x).const_sub 1).const_mul κ).const_add 1
  have t1 : ∀ q, ∀ᵐ x, Tendsto (fun k => cuspGrad κ ℓ c (ε k) q x) atTop
      (𝓝 (cuspGrad κ ℓ c 0 q x)) := fun q => (hσ.ae_ne c).mono fun x hx =>
    (((te x).const_mul κ).mul (ti x hx)).mul_const _
  have t2 : ∀ᵐ x, Tendsto (fun k => cuspLaplacian κ s ℓ c (ε k) x) atTop
      (𝓝 (cuspLaplacian κ s ℓ c 0 x)) := (hσ.ae_ne c).mono fun x hx =>
    ((te x).const_mul (κ * s)).mul (((ti x hx).const_mul 3).sub
      ((((ti x hx).pow 2).add ((ti x hx).pow 3)).const_mul _))
  have cst : ∀ {v : EuclideanSpace ℝ ι → F}, MemLp v 2 volume →
      L2Limit Set.univ (fun _ : ℕ => v) v := fun hv =>
    .of_integral_sq_sub (fun _ => hv) hv (by simp)
  have l0 : ∀ {v : EuclideanSpace ℝ ι → F}, MemLp v 2 volume →
      L2Limit Set.univ (fun k x => cusp κ ℓ c (ε k) x • v x) fun x => cusp κ ℓ c 0 x • v x :=
    fun hv => (cst hv).smul_tendsto (fun k => (m0 k).aestronglyMeasurable)
      (fun k => abs_cusp_le) (ae_of_all _ t0)
  have l1 : ∀ {v : EuclideanSpace ℝ ι → F}, MemLp v 2 volume → ∀ q,
      L2Limit Set.univ (fun k x => cuspGrad κ ℓ c (ε k) q x • v x)
        fun x => cuspGrad κ ℓ c 0 q x • v x :=
    fun hv q => (cst hv).smul_tendsto (fun k => (m1 k q).aestronglyMeasurable)
      (fun k => abs_cuspGrad_le hs q) (t1 q)
  have l2 : L2Limit Set.univ (fun k x => cuspLaplacian κ s ℓ c (ε k) x • w x)
      fun x => cuspLaplacian κ s ℓ c 0 x • w x := by
    refine .of_dominated (B := fun x => |κ| * s * (‖w x‖ + 3 * ‖‖ℓ x - c‖⁻¹ • w x‖))
      ((hH.memLp.norm.add ((hH.hardy hσ c).1.norm.const_mul 3)).const_mul _)
      (fun k => (m2 k).aestronglyMeasurable.smul hH.memLp.aestronglyMeasurable) (fun k => ?_)
      (t2.mono fun x hx => hx.smul_const _)
    filter_upwards [hσ.ae_ne c] with x hx
    rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_inv, norm_norm]
    calc _ ≤ |κ| * s * (1 + 3 * (softLen ℓ c (ε k) x)⁻¹) * ‖w x‖ :=
          mul_le_mul_of_nonneg_right (abs_cuspLaplacian_le hs.nonneg x) (norm_nonneg _)
      _ ≤ |κ| * s * (1 + 3 * ‖ℓ x - c‖⁻¹) * ‖w x‖ := by
          have := softLen_inv_le_inv (ε := ε k) hx
          have := hs.nonneg
          gcongr
      _ = _ := by ring
  have s1 : ∀ q, L2Limit Set.univ
      (fun k x => cusp κ ℓ c (ε k) x • g q x + cuspGrad κ ℓ c (ε k) q x • w x)
      fun x => cusp κ ℓ c 0 x • g q x + cuspGrad κ ℓ c 0 q x • w x := fun q =>
    (l0 (hH.memLp_gradient q)).add (l1 hH.memLp q)
  have s2 := ((l0 h.memLp_laplacian).add ((L2Limit.sum (s := Finset.univ) fun q _ =>
    l1 (hH.memLp_gradient q) q).const_smul 2)).add l2
  refine .of_limit (fun k => ?_) (l0 hH.memLp) s1 s2
  have h1 := h.smul_of_memLp (contDiff_cusp (κ := κ) (ℓ := ℓ) (c := c) (hε k))
  simp only [partialDeriv_cusp (hε k), laplacian_cusp hs (hε k)] at h1
  exact h1 ((l0 hH.memLp).memLp k) (fun q => (s1 q).memLp k) (s2.memLp k)

/-- **The product with all factors.** -/
theorem HasH2Laplacian.exists_remove_poles {P : Type*} {ℓ : P → EuclideanSpace ℝ ι →L[ℝ] R3}
    {σ : P → Fin 3 → ι} {s : P → ℝ} (hσ : ∀ p, IsRelative (ℓ p) (σ p))
    (hs : ∀ p, HasRate (ℓ p) (s p)) (c : P → R3) {κ : P → ℝ} (hκ : ∀ p, -1 < κ p) (S : Finset P)
    (h : HasH2Laplacian w g l) {C : ℝ}
    (hl : ∀ᵐ x, ‖l x + (∑ p ∈ S, 2 * κ p * s p * ‖ℓ p x - c p‖⁻¹) • w x‖ ≤
      C * (‖w x‖ + ∑ q, ‖g q x‖)) :
    ∃ (w' : EuclideanSpace ℝ ι → F) (g' : ι → EuclideanSpace ℝ ι → F)
      (l' : EuclideanSpace ℝ ι → F) (C' : ℝ), HasH2Laplacian w' g' l' ∧
      (∀ᵐ x, ‖l' x‖ ≤ C' * (‖w' x‖ + ∑ q, ‖g' q x‖)) ∧
      ∀ᵐ x, ‖w x‖ + ∑ q, ‖g q x‖ ≤ C' * (‖w' x‖ + ∑ q, ‖g' q x‖) := by
  classical
  induction S using Finset.induction_on generalizing w g l C with
  | empty =>
    refine ⟨w, g, l, max C 1, h, hl.mono fun x hx => ?_, ae_of_all _ fun x => ?_⟩
    · simp only [Finset.sum_empty, zero_smul, add_zero] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  | insert p S hp ih =>
    set b := cusp (κ p) (ℓ p) (c p) 0 with hb
    set db := cuspGrad (κ p) (ℓ p) (c p) 0 with hdb
    set d := min 1 (1 + κ p)
    have hd : 0 < d := lt_min one_pos (by linarith [hκ p])
    set D := |κ p| * √(s p)
    have hD : 0 ≤ D := by positivity
    set E := |κ p| * s p * (3 + 2 * |κ p|)
    have hE : 0 ≤ E := by have := (hs p).nonneg; positivity
    set N : ℝ := (Fintype.card ι : ℝ)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    set K := d⁻¹ * (1 + N * (D * d⁻¹))
    have hK : 0 ≤ K := by positivity
    -- The old function in terms of the new one.
    have h1 : ∀ x, ‖w x‖ + ∑ q, ‖g q x‖ ≤
        K * (‖b x • w x‖ + ∑ q, ‖b x • g q x + db q x • w x‖) := fun x => by
      have b0 : d ≤ |b x| := (min_le_cusp x).trans (le_abs_self _)
      have e1 : ∀ v : F, ‖v‖ ≤ d⁻¹ * ‖b x • v‖ := fun v => by
        rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [← inv_mul_cancel₀ hd.ne']
        exact mul_le_mul_of_nonneg_left b0 (by positivity)
      have e2 : ∀ q, ‖g q x‖ ≤
          d⁻¹ * (‖b x • g q x + db q x • w x‖ + D * (d⁻¹ * ‖b x • w x‖)) := fun q => by
        refine (e1 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have e3 : ‖db q x • w x‖ ≤ D * (d⁻¹ * ‖b x • w x‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_cuspGrad_le (hs p) q x) (e1 _) (norm_nonneg _) hD
        have e4 := norm_sub_le (b x • g q x + db q x • w x) (db q x • w x)
        rw [add_sub_cancel_right] at e4
        linarith
      have e5 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => e2 q
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at e5
      have e6 : 0 ≤ d⁻¹ * (N * (D * d⁻¹)) * ∑ q, ‖b x • g q x + db q x • w x‖ := by positivity
      calc _ ≤ d⁻¹ * ‖b x • w x‖ + d⁻¹ * (∑ q, ‖b x • g q x + db q x • w x‖ +
            N * (D * (d⁻¹ * ‖b x • w x‖))) := add_le_add (e1 _) e5
        _ ≤ _ := by
          simp only [K]
          linarith
    have h2 : ∀ᵐ x, ‖b x • l x + (2 : ℝ) • ∑ q, db q x • g q x +
        cuspLaplacian (κ p) (s p) (ℓ p) (c p) 0 x • w x +
          (∑ p ∈ S, 2 * κ p * s p * ‖ℓ p x - c p‖⁻¹) • b x • w x‖ ≤
        ((1 + |κ p|) * |C| + 2 * D + E) * K *
          (‖b x • w x‖ + ∑ q, ‖b x • g q x + db q x • w x‖) := by
      filter_upwards [hl, (hσ p).ae_ne (c p)] with x hx hx'
      set A := ‖w x‖ + ∑ q, ‖g q x‖ with hA
      have hA0 : 0 ≤ A := by positivity
      rw [Finset.sum_insert hp] at hx
      set T := ∑ p ∈ S, 2 * κ p * s p * ‖ℓ p x - c p‖⁻¹
      set L := cuspLaplacian (κ p) (s p) (ℓ p) (c p) 0 x
      have e1 : b x • l x + (2 : ℝ) • ∑ q, db q x • g q x + L • w x + T • b x • w x =
          b x • (l x + (2 * κ p * s p * ‖ℓ p x - c p‖⁻¹ + T) • w x) +
            (2 : ℝ) • ∑ q, db q x • g q x +
              (L - 2 * κ p * s p * ‖ℓ p x - c p‖⁻¹ * b x) • w x := by module
      rw [e1]
      have e2 : ‖b x • (l x + (2 * κ p * s p * ‖ℓ p x - c p‖⁻¹ + T) • w x)‖ ≤
          (1 + |κ p|) * (|C| * A) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_cusp_le x)
          (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hA0)) (norm_nonneg _)
          (by positivity)
      have e3 : ‖(2 : ℝ) • ∑ q, db q x • g q x‖ ≤ 2 * (D * A) := by
        rw [norm_smul, Real.norm_eq_abs, abs_two]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) zero_le_two
        calc _ ≤ ∑ q, D * ‖g q x‖ := Finset.sum_le_sum fun q _ => by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (abs_cuspGrad_le (hs p) q x) (norm_nonneg _)
          _ = D * ∑ q, ‖g q x‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hD
      have e4 : ‖(L - 2 * κ p * s p * ‖ℓ p x - c p‖⁻¹ * b x) • w x‖ ≤ E * A := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_cuspLaplacian_sub_le (hs p).nonneg hx')
          (le_add_of_nonneg_right (by positivity)) (norm_nonneg _) hE
      have e5 : ((1 + |κ p|) * |C| + 2 * D + E) * A ≤ ((1 + |κ p|) * |C| + 2 * D + E) *
          (K * (‖b x • w x‖ + ∑ q, ‖b x • g q x + db q x • w x‖)) :=
        mul_le_mul_of_nonneg_left (h1 x) (by positivity)
      calc _ ≤ (1 + |κ p|) * (|C| * A) + 2 * (D * A) + E * A :=
            (norm_add₃_le).trans (add_le_add_three e2 e3 e4)
        _ = ((1 + |κ p|) * |C| + 2 * D + E) * A := by ring
        _ ≤ _ := e5.trans_eq (by ring)
    obtain ⟨w', g', l', C', h', hl', hw'⟩ := ih (h.cusp_smul (hσ p) (hs p) (c p) (κ p)) h2
    refine ⟨w', g', l', max C' (K * C'), h', hl'.mono fun x hx => hx.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · filter_upwards [hw'] with x hx
      calc _ ≤ K * (C' * (‖w' x‖ + ∑ q, ‖g' q x‖)) :=
            (h1 x).trans (mul_le_mul_of_nonneg_left hx hK)
        _ = K * C' * (‖w' x‖ + ∑ q, ‖g' q x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma sq_add_sum_le (a : ℝ) (b : ι → ℝ) :
    (a + ∑ q, b q) ^ 2 ≤ (Fintype.card ι + 1) * (a ^ 2 + ∑ q, b q ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option ι)))
    (f := fun o => o.elim a b)
  simpa [Fintype.sum_option] using h

/-- **The gradient near one position.** Without poles in the equation, the integral of
`|w|² + |∇w|²` over the configurations with `|y| < r` is at most `B r³`. -/
theorem HasH2Laplacian.exists_integral_ball_gradient_le (h : HasH2Laplacian w g l) {C : ℝ}
    (hl : ∀ᵐ x, ‖l x‖ ≤ C * (‖w x‖ + ∑ q, ‖g q x‖)) (hσ : IsRelative ℓ σ) (hs : HasRate ℓ s)
    (hs0 : 0 < s) : ∃ B, 0 ≤ B ∧ ∀ (c : R3) (r : ℝ), 0 < r →
      ∫ x in {x | ‖ℓ x - c‖ < r}, (‖w x‖ ^ 2 + ∑ q, ‖g q x‖ ^ 2) ≤ B * r ^ 3 := by
  have hinj : Function.Injective σ := fun a b hab => by
    have h1 := (hσ a).symm.trans ((congrArg (fun i => ℓ (EuclideanSpace.single i 1)) hab).trans
      (hσ b))
    by_contra hne
    simpa [hne] using congrArg (fun v : R3 => v a) h1
  have hH := h.hasH1Gradient
  obtain ⟨u, hh, hu, hlap⟩ := h.exists_testLimit
  obtain ⟨C₁, hC₁, hball⟩ := HasH2Laplacian.exists_integral_ball_le ι F
  have i0 := hH.memLp.integrable_norm_pow two_ne_zero
  have i1 := fun q => (hH.memLp_gradient q).integrable_norm_pow two_ne_zero
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set M := C ^ 2 * (N + 1)
  have hM : 0 ≤ M := by positivity
  set K := 2 * M + √s * (1 + N * M)
  have hK : 0 ≤ K := by positivity
  set A := (∫ x, ‖w x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2
  set J := (∫ x, ‖w x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + (4 * (∑ a, ∫ x, ‖g (σ a) x‖ ^ 2) +
    ∑ i, 4 * ∑ a, ∫ x, ‖hh i (σ a) x‖ ^ 2)
  have hA : 0 ≤ A := by positivity
  have hJ : 0 ≤ J := by positivity
  refine ⟨C₁ * A + 4 / s * (K * J), by positivity, fun c r hr => ?_⟩
  set G := softInv ℓ c r
  have hG := contDiff_softInv (ℓ := ℓ) (c := c) hr
  have hG0 : ∀ x, 0 < G x := softInv_pos hr
  have hGr : ∀ x, G x ≤ r⁻¹ := softLen_inv_le hr
  -- The weight `G²` costs one derivative.
  have hw2 : ∀ {v : EuclideanSpace ℝ ι → F} {dv : ι → EuclideanSpace ℝ ι → F},
      HasH1Gradient v dv → Integrable (fun x => G x ^ 2 * ‖v x‖ ^ 2) ∧
        ∫ x, G x ^ 2 * ‖v x‖ ^ 2 ≤ 4 * ∑ a, ∫ x, ‖dv (σ a) x‖ ^ 2 := by
    intro v dv hv
    have e1 : ∀ x, G x ^ 2 * ‖v x‖ ^ 2 = ‖G x • v x‖ ^ 2 := fun x => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have m1 : MemLp (fun x => G x • v x) 2 volume :=
      memLp_smul_of_bounded hG.continuous.aestronglyMeasurable
        (fun x => by rw [abs_of_pos (hG0 x)]; exact hGr x) hv.memLp
    obtain ⟨m2, h2⟩ := hv.hardy hσ c
    simp only [e1]
    refine ⟨m1.integrable_norm_pow two_ne_zero, (integral_mono_ae
      (m1.integrable_norm_pow two_ne_zero) (m2.integrable_norm_pow two_ne_zero) ?_).trans h2⟩
    filter_upwards [hσ.ae_ne c] with x hx
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hG0 x), abs_norm]
    have h3 : G x ≤ ‖ℓ x - c‖⁻¹ := softLen_inv_le_inv hx
    have h4 := (hG0 x).le
    gcongr
  have j0 := hw2 hH
  have j1 := fun i => hw2 (hu.hasH1Gradient_gradient i)
  set Q : EuclideanSpace ℝ ι → ℝ := fun x => ‖w x‖ ^ 2 + ∑ q, ‖g q x‖ ^ 2
  have hQ : ∀ x, 0 ≤ Q x := fun x => by positivity
  have iQ : Integrable Q := i0.add (integrable_finsetSum _ fun q _ => i1 q)
  have iQ2 : Integrable fun x => G x ^ 2 * Q x := by
    simp only [Q, mul_add, Finset.mul_sum]
    exact j0.1.add (integrable_finsetSum _ fun q _ => (j1 q).1)
  have hQJ : ∫ x, (Q x + G x ^ 2 * Q x) ≤ J := by
    rw [integral_add iQ iQ2]
    refine add_le_add ?_ ?_
    · rw [integral_add i0 (integrable_finsetSum _ fun q _ => i1 q),
        integral_finsetSum _ fun q _ => i1 q]
    · simp only [Q, mul_add, Finset.mul_sum]
      rw [integral_add j0.1 (integrable_finsetSum _ fun q _ => (j1 q).1),
        integral_finsetSum _ fun q _ => (j1 q).1]
      refine add_le_add (j0.2.trans_eq (Finset.mul_sum _ _ _)) (Finset.sum_le_sum fun q _ =>
        (j1 q).2.trans_eq (Finset.mul_sum _ _ _))
  -- The bound of the source.
  have hl2 : ∀ᵐ x, ‖l x‖ ^ 2 ≤ M * Q x := hl.mono fun x hx => by
    calc _ ≤ (C * (‖w x‖ + ∑ q, ‖g q x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = C ^ 2 * (‖w x‖ + ∑ q, ‖g q x‖) ^ 2 := by ring
      _ ≤ C ^ 2 * ((N + 1) * Q x) :=
        mul_le_mul_of_nonneg_left (sq_add_sum_le _ _) (sq_nonneg _)
      _ = _ := by ring
  have b1 : ∀ i x, |partialDeriv i G x| ≤ √s * r⁻¹ ^ 2 := fun i x =>
    (abs_partialDeriv_softInv_le hs hr i x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 x).le (hGr x) 2) (Real.sqrt_nonneg s))
  have b2 : ∀ i x, |partialDeriv i (partialDeriv i G) x| ≤ 3 * s * r⁻¹ ^ 3 := fun i x =>
    (abs_partialDeriv_partialDeriv_softInv_le hs hr i x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 x).le (hGr x) 3) (by positivity))
  have key := hu.integral_laplacian_mul_gradient_le hG (fun x => (hG0 x).le)
    (C := r⁻¹ + √s * r⁻¹ ^ 2 + 3 * s * r⁻¹ ^ 3)
    (fun x => ((abs_of_pos (hG0 x)).trans_le (hGr x)).trans
      (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)))
    (fun i x => (b1 i x).trans (by
      have h2 : 0 ≤ r⁻¹ + 3 * s * r⁻¹ ^ 3 := by positivity
      linarith))
    (fun i x => (b2 i x).trans (le_add_of_nonneg_left (by positivity)))
  have cG := hG.continuous
  have c1 := fun i => (contDiff_partialDeriv hG i).continuous
  have c2 := fun i => (contDiff_partialDeriv (contDiff_partialDeriv hG i) i).continuous
  -- The left side of the identity.
  set f : EuclideanSpace ℝ ι → ℝ := fun x => ∑ q, ‖g q x‖ ^ 2
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have k1 : ∀ i k, Integrable fun x =>
      ⟪partialDeriv k (partialDeriv k G) x • g i x, g i x⟫_ℝ := fun i k =>
    integrable_inner_of_memLp (memLp_smul_of_bounded (c2 k).aestronglyMeasurable (b2 k)
      (hH.memLp_gradient i)) (hH.memLp_gradient i)
  have k2 : ∀ x, ∑ i, ∑ k, ⟪partialDeriv k (partialDeriv k G) x • g i x, g i x⟫_ℝ =
      -(3 * s * r ^ 2 * G x ^ 5 * f x) := fun x => by
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, ← Finset.sum_mul,
      ← Finset.mul_sum, G, sum_partialDeriv_softInv hs hr]
    ring
  have k3 : ∑ i, ∑ k, ∫ x, ⟪partialDeriv k (partialDeriv k G) x • g i x, g i x⟫_ℝ =
      -∫ x, 3 * s * r ^ 2 * G x ^ 5 * f x := by
    rw [← integral_neg]
    simp only [← k2]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => k1 i k]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => k1 i k).symm
  have k4 : Integrable fun x => 3 * s * r ^ 2 * G x ^ 5 * f x := by
    have := (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun k _ => k1 i k).neg
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.neg_apply, k2, neg_neg])
  -- The right side.
  have r1 : Integrable fun x => ⟪G x • l x, l x⟫_ℝ :=
    integrable_inner_of_memLp (memLp_smul_of_bounded cG.aestronglyMeasurable
      (fun x => by rw [abs_of_pos (hG0 x)]; exact hGr x) h.memLp_laplacian) h.memLp_laplacian
  have r2 : ∀ i, Integrable fun x => ⟪partialDeriv i G x • g i x, l x⟫_ℝ := fun i =>
    integrable_inner_of_memLp (memLp_smul_of_bounded (c1 i).aestronglyMeasurable (b1 i)
      (hH.memLp_gradient i)) h.memLp_laplacian
  have r3 : 2 * (∫ x, ⟪G x • l x, l x⟫_ℝ) + 2 * ∑ i, ∫ x, ⟪partialDeriv i G x • g i x, l x⟫_ℝ ≤
      K * J := by
    rw [← integral_finsetSum _ fun i _ => r2 i, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (r1.const_mul 2) ((integrable_finsetSum _ fun i _ => r2 i).const_mul 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQJ hK)
    rw [← integral_const_mul]
    refine integral_mono_ae ((r1.const_mul 2).add ((integrable_finsetSum _
      fun i _ => r2 i).const_mul 2)) ((iQ.add iQ2).const_mul K) ?_
    filter_upwards [hl2] with x hx
    have e1 : ⟪G x • l x, l x⟫_ℝ ≤ (1 + G x ^ 2) * (M * Q x) := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_le_mul (by nlinarith [sq_nonneg (G x - 1), hG0 x]) hx (sq_nonneg _)
        (by positivity)
    have e2 : ∀ i, 2 * ⟪partialDeriv i G x • g i x, l x⟫_ℝ ≤
        √s * G x ^ 2 * (‖g i x‖ ^ 2 + M * Q x) := fun i => by
      have e3 : ⟪partialDeriv i G x • g i x, l x⟫_ℝ ≤ √s * G x ^ 2 * (‖g i x‖ * ‖l x‖) := by
        rw [real_inner_smul_left]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (abs_partialDeriv_softInv_le hs hr i x) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      have e4 : 2 * (‖g i x‖ * ‖l x‖) ≤ ‖g i x‖ ^ 2 + M * Q x := by
        nlinarith [sq_nonneg (‖g i x‖ - ‖l x‖)]
      nlinarith [mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ √s * G x ^ 2)]
    have e5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e2 i
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at e5
    have e6 : f x ≤ Q x := le_add_of_nonneg_left (sq_nonneg _)
    have e7 : √s * G x ^ 2 * (f x + N * (M * Q x)) ≤ √s * G x ^ 2 * (Q x + N * (M * Q x)) := by
      gcongr
    have e8 : 0 ≤ √s * (1 + N * M) * Q x := mul_nonneg (by positivity) (hQ x)
    change _ ≤ K * (Q x + G x ^ 2 * Q x)
    calc _ ≤ 2 * ((1 + G x ^ 2) * (M * Q x)) + √s * G x ^ 2 * (Q x + N * (M * Q x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 zero_le_two) (e5.trans e7)
      _ ≤ _ := by
        simp only [K]
        linarith
  have r4 : 2 * (∫ x, ⟪G x • ∑ i, hh i i x, ∑ i, hh i i x⟫_ℝ) +
      2 * ∑ i, ∫ x, ⟪partialDeriv i G x • g i x, ∑ i, hh i i x⟫_ℝ =
      2 * (∫ x, ⟪G x • l x, l x⟫_ℝ) + 2 * ∑ i, ∫ x, ⟪partialDeriv i G x • g i x, l x⟫_ℝ := by
    congr 2
    · exact integral_congr_ae (hlap.mono fun x hx => by simp only [hx])
    · exact Finset.sum_congr rfl fun i _ =>
        integral_congr_ae (hlap.mono fun x hx => by simp only [hx])
  rw [k3, neg_neg, r4] at key
  -- The ball.
  have hms : MeasurableSet {x | ‖ℓ x - c‖ < r} :=
    measurableSet_lt (by fun_prop) measurable_const
  have ifi : Integrable f := integrable_finsetSum _ fun q _ => i1 q
  have z1 : ∫ x in {x | ‖ℓ x - c‖ < r}, f x ≤ 4 / s * r ^ 3 * (K * J) := by
    calc _ ≤ ∫ x in {x | ‖ℓ x - c‖ < r}, 4 / s * r ^ 3 * (3 * s * r ^ 2 * G x ^ 5 * f x) := by
          refine setIntegral_mono_on ifi.integrableOn (k4.const_mul _).integrableOn hms
            fun x hx => ?_
          have h1 := mul_le_mul_of_nonneg_left (le_softInv_of_lt hr hx)
            (by positivity : 0 ≤ 4 * r ^ 3)
          have h2 : 4 * r ^ 3 * (1 / 4 * (r ^ 3)⁻¹) = 1 := by field_simp
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_right h1 (hf0 x)
          have h4 : 4 / s * r ^ 3 * (3 * s * r ^ 2 * G x ^ 5 * f x) =
              4 * r ^ 3 * (3 * r ^ 2 * G x ^ 5) * f x := by field_simp
          rw [h4]
          linarith
      _ ≤ ∫ x, 4 / s * r ^ 3 * (3 * s * r ^ 2 * G x ^ 5 * f x) :=
          setIntegral_le_integral (k4.const_mul _) (ae_of_all _ fun x => by
            have := (hG0 x).le
            have := hf0 x
            simp only [Pi.zero_apply]
            positivity)
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (key.trans r3) (by positivity)
  have z2 := hball w g l h ℓ σ hσ hinj c r hr
  rw [integral_add i0.integrableOn ifi.integrableOn]
  calc _ ≤ C₁ * r ^ 3 * A + 4 / s * r ^ 3 * (K * J) := add_le_add z2 z1
    _ = _ := by ring

end MolecularGround
