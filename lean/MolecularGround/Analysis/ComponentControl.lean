module

public import MolecularGround.Analysis.RealComponents
public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.NearlyIon
public import MolecularGround.Analysis.Factors

/-!
# A function is controlled by its components along the localized solutions

Let `U(X, y)` depend slowly on the positions `X` of the electrons that leave, let it nearly solve
the equation of the electrons that stay, and let it have an exponential weight in `y`. Then its norm
is bounded by the norms of its components along finitely many real functions `φⱼ(y)`, which span the
localized solutions of this equation (`exists_component_bound`). For functions of `y` alone this
follows from local compactness.
-/

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {κ : Type*}

/-- Real solutions `φⱼ` in `H²` of `H_q φ = L φ`. A localized solution that is orthogonal to all of
them is zero. -/
structure IsSolutionBasis (mol : Molecule) (L : ℝ) (φ : κ → Config q → ℝ) : Prop where
  memH2 : ∀ j, ∃ dφ lφ, HasH2Laplacian (φ j) dφ lφ ∧
    lφ =ᵐ[volume] fun y => 2 * ((mol.coulombEnergy y - L) * φ j y)
  eq_zero : ∀ w : Config q → ℂ, IsLocalizedSolution mol L w → (∀ j, ∫ y, φ j y • w y = 0) →
    w =ᵐ[volume] 0

lemma IsSolutionBasis.memLp {mol : Molecule} {L : ℝ} {φ : κ → Config q → ℝ}
    (h : IsSolutionBasis mol L φ) (j : κ) : MemLp (φ j) 2 volume := by
  obtain ⟨_, _, h1, -⟩ := h.memH2 j
  exact h1.hasH1Gradient.memLp

/-- The real and the imaginary parts of finitely many solutions that span the space. -/
lemma exists_isSolutionBasis {mol : Molecule} {L : ℝ} {N : ℕ} {u : Fin N → Config q → ℂ}
    (hu : ∀ j, IsLocalizedSolution mol L (u j)) (h : ∀ w : Config q → ℂ,
      IsLocalizedSolution mol L w → ∃ c : Fin N → ℂ, w =ᵐ[volume] fun y => ∑ j, c j * u j y) :
    ∃ φ : Fin N ⊕ Fin N → Config q → ℝ, IsSolutionBasis mol L φ := by
  have hu2 : ∀ j, MemLp (u j) 2 volume := fun j => (hu j).memH1.choose_spec.memLp
  refine ⟨Sum.elim (fun j y => (u j y).re) fun j y => (u j y).im, ⟨?_, fun w hw h0 => ?_⟩⟩
  · have h1 : ∀ (T : ℂ →L[ℝ] ℝ) (j : Fin N), ∃ dφ lφ, HasH2Laplacian (fun y => T (u j y)) dφ lφ ∧
        lφ =ᵐ[volume] fun y => 2 * ((mol.coulombEnergy y - L) * T (u j y)) := fun T j => by
      obtain ⟨g, hg⟩ := (hu j).exists_isH2Solution
      refine ⟨_, _, HasH2Laplacian.clm hg T, ae_of_all _ fun y => ?_⟩
      simp only [map_smul, smul_eq_mul, mul_assoc]
    rintro (j | j)
    · exact h1 Complex.reCLM j
    · exact h1 Complex.imCLM j
  · have hw2 : MemLp w 2 volume := hw.memH1.choose_spec.memLp
    obtain ⟨c, hc⟩ := h w hw
    have h1 : ∀ j, ∫ y, inner ℂ (u j y) (w y) = 0 := fun j => by
      have h2 : ∀ y, inner ℂ (u j y) (w y) =
          (u j y).re • w y - Complex.I * ((u j y).im • w y) := fun y => by
        apply Complex.ext <;> simp [RCLike.inner_apply, mul_comm]
        ring
      have h3 := h0 (.inl j)
      have h4 := h0 (.inr j)
      simp only [Sum.elim_inl, Sum.elim_inr] at h3 h4
      have i1 : Integrable fun y => (u j y).re • w y :=
        L2Limit.integrable_smul (Complex.reCLM.comp_memLp' (hu2 j)) hw2
      have i2 : Integrable fun y => (u j y).im • w y :=
        L2Limit.integrable_smul (Complex.imCLM.comp_memLp' (hu2 j)) hw2
      simp only [h2]
      rw [integral_sub i1 (i2.const_mul _), integral_const_mul, h3, h4, mul_zero, sub_zero]
    have i3 : ∀ j, Integrable fun y => inner ℂ (u j y) (w y) := fun j => by
      refine (L2.integrable_inner (𝕜 := ℂ) ((hu2 j).toLp _) (hw2.toLp _)).congr ?_
      filter_upwards [(hu2 j).coeFn_toLp, hw2.coeFn_toLp] with y h3 h4
      rw [h3, h4]
    have h2 : ∫ y, ((‖w y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      calc ∫ y, ((‖w y‖ ^ 2 : ℝ) : ℂ) =
            ∫ y, ∑ j, (starRingEnd ℂ) (c j) * inner ℂ (u j y) (w y) := by
            refine integral_congr_ae (hc.mono fun y hy => ?_)
            have h3 : inner ℂ (w y) (w y) = ((‖w y‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K]
              norm_cast
            simp only
            rw [← h3]
            nth_rw 1 [hy]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← smul_eq_mul, inner_smul_left]
        _ = 0 := by
            rw [integral_finsetSum _ fun j _ => (i3 j).const_mul _]
            exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, h1 j, mul_zero]
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg
      (fun _ => sq_nonneg _) (hw2.integrable_norm_pow two_ne_zero)] at h2
    filter_upwards [h2] with y hy
    simpa using hy

/-- **Functions of the electrons that stay.** The norm of a function with an exponential weight is
bounded by its components along the solutions and by `(H_q - L) w`, up to a small part of the norm
with the weight. -/
theorem IsSolutionBasis.exists_norm_le [Fintype κ] {mol : Molecule} {L : ℝ} {φ : κ → Config q → ℝ}
    (hφ : IsSolutionBasis mol L φ) (hLC : LocalCompactness) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w l : Config q → ℂ) (g : Fin q × Fin 3 → Config q → ℂ),
      HasH2Laplacian w g l → MemLp (fun y => Real.exp (β * ‖y‖) • w y) 2 volume →
      ∫ y, ‖w y‖ ^ 2 ≤ K * ((∑ j, ‖∫ y, φ j y • w y‖ ^ 2) + ∫ y, ‖mol.shifted L w l y‖ ^ 2) +
        τ * ∫ y, ‖Real.exp (β * ‖y‖) • w y‖ ^ 2 := by
  by_contra hc
  push Not at hc
  -- A sequence of functions with norm one.
  have h : ∀ k : ℕ, ∃ (w l : Config q → ℂ) (g : Fin q × Fin 3 → Config q → ℂ),
      HasH2Laplacian w g l ∧ MemLp (fun y => Real.exp (β * ‖y‖) • w y) 2 volume ∧
      ∫ y, ‖w y‖ ^ 2 = 1 ∧ (∑ j, ‖∫ y, φ j y • w y‖ ^ 2) ≤ 1 / ((k : ℝ) + 1) ∧
      ∫ y, ‖mol.shifted L w l y‖ ^ 2 ≤ 1 / ((k : ℝ) + 1) ∧
      ∫ y, ‖Real.exp (β * ‖y‖) • w y‖ ^ 2 ≤ 1 / τ := by
    intro k
    obtain ⟨w, l, g, h1, h2, h3⟩ := hc ((k : ℝ) + 1) (by positivity)
    set M := ∫ y, ‖w y‖ ^ 2 with hM
    have p1 : 0 ≤ ∑ j, ‖∫ y, φ j y • w y‖ ^ 2 := by positivity
    have p2 : 0 ≤ ∫ y, ‖mol.shifted L w l y‖ ^ 2 := by positivity
    have p3 : 0 ≤ ∫ y, ‖Real.exp (β * ‖y‖) • w y‖ ^ 2 := by positivity
    have hM0 : 0 < M := lt_of_le_of_lt (by positivity) h3
    set c := (√M)⁻¹ with hc
    have hc0 : 0 ≤ c := by positivity
    have hc2 : c ^ 2 * M = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hM0.le, inv_mul_cancel₀ hM0.ne']
    have hn : ∀ v : ℂ, ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := fun v => by
      rw [norm_smul, Real.norm_of_nonneg hc0, mul_pow]
    refine ⟨_, _, _, h1.const_smul c, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [smul_comm c, Pi.smul_def] using h2.const_smul c
    · simp only [hn]
      rw [integral_const_mul, ← hM, hc2]
    · have h4 : ∀ j, ∫ y, φ j y • c • w y = c • ∫ y, φ j y • w y := fun j => by
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun y => smul_comm _ _ _)
      simp only [h4, hn]
      rw [← Finset.mul_sum, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3.le (sq_nonneg c), mul_nonneg (sq_nonneg c) p2,
        mul_nonneg (sq_nonneg c) (mul_nonneg hτ.le p3), mul_nonneg (sq_nonneg c) p1,
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          (mul_nonneg (sq_nonneg c) p2)]
    · have h4 : ∀ y, mol.shifted L (fun y => c • w y) (fun y => c • l y) y =
          c • mol.shifted L w l y := fun y => by
        simp only [Molecule.shifted]
        module
      simp only [h4, hn]
      rw [integral_const_mul, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3.le (sq_nonneg c), mul_nonneg (sq_nonneg c) p2,
        mul_nonneg (sq_nonneg c) (mul_nonneg hτ.le p3), mul_nonneg (sq_nonneg c) p1,
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          (mul_nonneg (sq_nonneg c) p1)]
    · have h4 : ∀ y, Real.exp (β * ‖y‖) • c • w y = c • Real.exp (β * ‖y‖) • w y := fun y =>
        smul_comm _ _ _
      simp only [h4, hn]
      rw [integral_const_mul, le_div_iff₀ hτ]
      nlinarith [mul_le_mul_of_nonneg_left h3.le (sq_nonneg c), mul_nonneg (sq_nonneg c)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (add_nonneg p1 p2))]
  choose w l g h1 h2 h3 h4 h5 h6 using h
  obtain ⟨ψ, u, G, hψ, hu⟩ := hLC.exists_solution mol hβ (κ := Unit) (w := fun k _ => w k)
    (l := fun k _ => l k) (g := fun k _ => g k) (fun k _ => h1 k) (fun k _ => ⟨h2 k, h6 k⟩)
    fun _ => squeeze_zero (fun k => by positivity) h5 tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hlim, -, hsol⟩ := hu ()
  have h7 := hφ.eq_zero _ hsol fun j => by
    have h8 := (hlim.tendsto_integral_smul (hφ.memLp j)).norm.pow 2
    have h9 : Tendsto (fun k => ‖∫ y, φ j y • w (ψ k) y‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k => by positivity) (fun k => (Finset.single_le_sum
        (f := fun j => ‖∫ y, φ j y • w (ψ k) y‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ j)).trans (h4 (ψ k)))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    simpa using tendsto_nhds_unique h8 h9
  have h8 := hlim.tendsto_integral_sq
  simp only [h3] at h8
  have h9 : ∫ y, ‖u () y‖ ^ 2 = 0 := by
    rw [integral_congr_ae (h7.mono fun y hy => by simp only [hy]; rfl)]
    simp
  rw [h9] at h8
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h8)

namespace Division

variable (e : Division n m q)

/-- A component of an average is the average of the component. -/
lemma integral_smul_average_eq {ζ : Config m → ℝ} (hζ : IsTest ζ) {φ : Config q → ℝ}
    (hφ : MemLp φ 2 volume) {u : Config n → ℂ} (hu : MemLp u 2 volume) :
    ∫ y, φ y • e.average ζ u y = ∫ X, ζ X • e.realComponent φ u X := by
  have h1 : Integrable (fun p : Config m × Config q => (ζ p.1 * φ p.2) • u (e.join p.1 p.2))
      (volume.prod volume) := by
    have h2 := (e.integrable_join (hu.integrable_norm_pow two_ne_zero)).1
    have h3 : Integrable (fun p : Config m × Config q => ζ p.1 ^ 2 * φ p.2 ^ 2)
        (volume.prod volume) := by
      have h4 := hζ.memLp.integrable_norm_pow two_ne_zero
      have h5 := hφ.integrable_norm_pow two_ne_zero
      simpa only [Real.norm_eq_abs, sq_abs] using h4.mul_prod h5
    refine (h3.add h2).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hζ.smooth.continuous.aestronglyMeasurable.comp_fst.mul
        hφ.aestronglyMeasurable.comp_snd).smul
          (e.aestronglyMeasurable_join hu.aestronglyMeasurable))
    · simp only [Pi.add_apply]
      rw [norm_smul, Real.norm_eq_abs, ← mul_pow, ← sq_abs (ζ p.1 * φ p.2)]
      nlinarith [sq_nonneg (|ζ p.1 * φ p.2| - ‖u (e.join p.1 p.2)‖),
        abs_nonneg (ζ p.1 * φ p.2), norm_nonneg (u (e.join p.1 p.2)),
        sq_nonneg |ζ p.1 * φ p.2|, sq_nonneg ‖u (e.join p.1 p.2)‖]
  have h2 := integral_integral_swap (f := fun X y => (ζ X * φ y) • u (e.join X y)) h1
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [average]
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun X => by simp only [smul_smul, mul_comm])
  · refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [realComponent]
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [smul_smul])

/-- The components of all averages of `u`. -/
lemma integral_realComponent_average {ζ : Config m → ℝ} (hζ : IsTest ζ) {φ : Config q → ℝ}
    (hφ : MemLp φ 2 volume) {u : Config n → ℂ} (hu : MemLp u 2 volume) :
    (Integrable fun a => ‖∫ y, φ y • e.average (fun X => ζ (X - a)) u y‖ ^ 2) ∧
      ∫ a, ‖∫ y, φ y • e.average (fun X => ζ (X - a)) u y‖ ^ 2 ≤
        (∫ z, |ζ z|) ^ 2 * ∫ X, ‖e.realComponent φ u X‖ ^ 2 := by
  have h1 := memLp_translationAverage (J := fun z : Config m => z) measurable_id
    (hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact)
      (e.memLp_realComponent hφ hu).2.1
  have h2 : ∀ a, ∫ y, φ y • e.average (fun X => ζ (X - a)) u y =
      translationAverage ζ (fun z : Config m => z) (e.realComponent φ u) a := fun a => by
    rw [e.integral_smul_average_eq (isTest_translate hζ a) hφ hu,
      ← integral_add_right_eq_self _ a]
    simp only [add_sub_cancel_right, translationAverage, add_comm a]
  simp only [h2]
  exact ⟨h1.1.integrable_norm_pow two_ne_zero, h1.2⟩

/-- **The components control a function that varies slowly.** The norm of `U` is bounded by its
components along the solutions, by `-½ΔU + (W(y) - L) U` and by the derivatives in the electrons
that leave, up to a small part of the norm with the weight. -/
theorem exists_component_bound [Fintype κ] {mol : Molecule} {L : ℝ} {φ : κ → Config q → ℝ}
    (hφ : IsSolutionBasis mol L φ) (hLC : LocalCompactness) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U lU : Config n → ℂ) (G : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian U G lU → MemLp (fun x => Real.exp (β * ‖e.staying x‖) • U x) 2 volume →
      MemLp (e.residual mol L U lU) 2 volume →
      ∫ x, ‖U x‖ ^ 2 ≤ K * ((∑ j, ∫ X, ‖e.realComponent (φ j) U X‖ ^ 2) +
        (∫ x, ‖e.residual mol L U lU x‖ ^ 2) +
        ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2) +
        τ * ∫ x, ‖Real.exp (β * ‖e.staying x‖) • U x‖ ^ 2 := by
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ := exists_isTest_integral_eq_one (Fin m × Fin 3)
  obtain ⟨C₁, hC₁, hlow⟩ := e.exists_le_integral_average hζ hζ1
  obtain ⟨K, hK, hKb⟩ := hφ.exists_norm_le hLC hβ (half_pos hτ)
  set c : ℝ := (Fintype.card (Fin m × Fin 3) : ℝ) with hc
  set S : ℝ := ∑ p : Fin m × Fin 3, (∫ X, |partialDeriv p ζ X|) ^ 2 with hS
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hS0 : 0 ≤ S := by positivity
  refine ⟨4 * K + 2 * K * (c * S) + C₁, by positivity, fun U lU G h hw hR => ?_⟩
  let T : (Config m → ℝ) → (Config n → ℂ) → Config m → ℝ := fun ζ u a =>
    ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2
  have hU := h.hasH1Gradient.memLp
  have hG := h.hasH1Gradient.memLp_gradient
  have hTi : ∀ {ζ : Config m → ℝ} {u : Config n → ℂ}, IsTest ζ → MemLp u 2 volume →
      Integrable (T ζ u) := fun hζ hu => (e.integral_average_translate hζ hu).1
  have hζa : ∫ X, |ζ X| = 1 := by
    rw [← hζ1]
    exact integral_congr_ae (ae_of_all _ fun X => abs_of_nonneg (hζ0 X))
  set V : Config n → ℂ := fun x => Real.exp (β * ‖e.staying x‖) • U x with hV
  have i1 := fun j => (e.integral_realComponent_average hζ (hφ.memLp j) hU).1
  have i2 := (hTi hζ hR).const_mul 2
  have i3 : Integrable fun a => ∑ p : Fin m × Fin 3,
      T (partialDeriv p ζ) (G (e (.inl p.1), p.2)) a :=
    integrable_finsetSum _ fun p _ => hTi (hζ.partialDeriv p) (hG _)
  -- The bound for the average near one position `a`.
  have h1 : ∀ a, T ζ U a ≤ K * ((∑ j, ‖∫ y, φ j y • e.average (fun X => ζ (X - a)) U y‖ ^ 2) +
      (2 * T ζ (e.residual mol L U lU) a + c * ∑ p : Fin m × Fin 3,
        T (partialDeriv p ζ) (G (e (.inl p.1), p.2)) a)) + τ / 2 * T ζ V a := fun a => by
    have hζ' := isTest_translate hζ a
    have h2 := e.integral_sq_shifted_average_le hζ' G h hR
    simp only [partialDeriv_translate] at h2
    have h3 := e.hasH2Laplacian_average hζ' h
    simp only [partialDeriv_translate] at h3
    have h4 : ∀ y, Real.exp (β * ‖y‖) • e.average (fun X => ζ (X - a)) U y =
        e.average (fun X => ζ (X - a)) V y := fun y =>
      (e.average_smul_staying _ (fun y => Real.exp (β * ‖y‖)) U y).symm
    have h5 := hKb _ _ _ h3 (by simpa only [h4] using (e.memLp_average hζ' hw).2.1)
    simp only [h4] at h5
    exact h5.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) hK) _)
  have h2 : ∫ a, T ζ U a ≤ K * ((∑ j, ∫ X, ‖e.realComponent (φ j) U X‖ ^ 2) +
      (2 * (∫ x, ‖e.residual mol L U lU x‖ ^ 2) + c * (S * ∑ p : Fin m × Fin 3,
        ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2))) + τ / 2 * ∫ x, ‖V x‖ ^ 2 := by
    have i4 := integrable_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => i1 j
    have i5 := i2.add (i3.const_mul c)
    have i6 := (hTi hζ hw).const_mul (τ / 2)
    refine (integral_mono (hTi hζ hU) (((i4.add i5).const_mul K).add i6) h1).trans ?_
    have h2 : ∫ a, (K * ((∑ j, ‖∫ y, φ j y • e.average (fun X => ζ (X - a)) U y‖ ^ 2) +
        (2 * T ζ (e.residual mol L U lU) a + c * ∑ p : Fin m × Fin 3,
          T (partialDeriv p ζ) (G (e (.inl p.1), p.2)) a)) + τ / 2 * T ζ V a) =
        K * ((∑ j, ∫ a, ‖∫ y, φ j y • e.average (fun X => ζ (X - a)) U y‖ ^ 2) +
        (2 * (∫ a, T ζ (e.residual mol L U lU) a) + c * ∑ p : Fin m × Fin 3,
          ∫ a, T (partialDeriv p ζ) (G (e (.inl p.1), p.2)) a)) + τ / 2 * ∫ a, T ζ V a := by
      refine (integral_add ((i4.add i5).const_mul K) i6).trans ?_
      rw [integral_const_mul, integral_const_mul]
      congr 2
      refine (integral_add i4 i5).trans (congrArg₂ _ (integral_finsetSum _ fun j _ => i1 j) ?_)
      refine (integral_add i2 (i3.const_mul c)).trans ?_
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ =>
        hTi (hζ.partialDeriv p) (hG _)]
    refine h2.le.trans ?_
    have b1 : ∀ j, ∫ a, ‖∫ y, φ j y • e.average (fun X => ζ (X - a)) U y‖ ^ 2 ≤
        ∫ X, ‖e.realComponent (φ j) U X‖ ^ 2 := fun j => by
      simpa only [hζa, one_pow, one_mul] using
        (e.integral_realComponent_average hζ (hφ.memLp j) hU).2
    have b2 : ∫ a, T ζ (e.residual mol L U lU) a ≤ ∫ x, ‖e.residual mol L U lU x‖ ^ 2 := by
      simpa only [hζa, one_pow, one_mul] using e.integral_average_translate_le hζ hR
    have b3 : ∫ a, T ζ V a ≤ ∫ x, ‖V x‖ ^ 2 := by
      simpa only [hζa, one_pow, one_mul] using e.integral_average_translate_le hζ hw
    have b4 : ∑ p : Fin m × Fin 3, ∫ a, T (partialDeriv p ζ) (G (e (.inl p.1), p.2)) a ≤
        S * ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2 := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      refine (e.integral_average_translate_le (hζ.partialDeriv p) (hG _)).trans
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact Finset.single_le_sum (f := fun p : Fin m × Fin 3 =>
        ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2) (fun p _ => integral_nonneg fun x => sq_nonneg _)
        (Finset.mem_univ p)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun j _ => b1 j)
      (add_le_add (mul_le_mul_of_nonneg_left b2 zero_le_two) (mul_le_mul_of_nonneg_left b4 hc0)))
        hK) (mul_le_mul_of_nonneg_left b3 (half_pos hτ).le)
  have h3 := hlow U G h.hasH1Gradient
  have p1 : 0 ≤ ∑ j, ∫ X, ‖e.realComponent (φ j) U X‖ ^ 2 := by positivity
  have p2 : 0 ≤ ∫ x, ‖e.residual mol L U lU x‖ ^ 2 := by positivity
  have p3 : 0 ≤ ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2 := by positivity
  set A := ∑ j, ∫ X, ‖e.realComponent (φ j) U X‖ ^ 2
  set B := ∫ x, ‖e.residual mol L U lU x‖ ^ 2
  set D := ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2
  have hcS : 0 ≤ c * S := mul_nonneg hc0 hS0
  have q1 := mul_nonneg hK p1
  have q2 := mul_nonneg hK p3
  have q3 := mul_nonneg (mul_nonneg hK hcS) (add_nonneg p1 p2)
  have q4 := mul_nonneg hC₁ (add_nonneg p1 p2)
  change ∫ x, ‖U x‖ ^ 2 ≤ 2 * (∫ a, T ζ U a) + C₁ * D at h3
  nlinarith

end Division

end MolecularGround
