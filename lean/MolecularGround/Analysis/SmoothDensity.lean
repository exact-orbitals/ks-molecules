module

public import MolecularGround.Analysis.DensityEquations
public import MolecularGround.Analysis.FieldRegularity
public import MolecularGround.Analysis.Waves

/-!
# The density of a solution is smooth off the nuclei

Let `φ` be a test function on `ℝ³` and `ξ` a test function that is one on the support of `φ`. If `f`
has all derivatives along the fields `L_c` of `ξ`, then the integrals of `φ(x_j) |f|²` against waves
in `x_j` decay faster than every power (`IsFieldRegular.exists_wave_le`). For `L_c` moves electron
`j` by the unit vector `c` where `φ(x_j) ≠ 0`, and the new terms have the same form: the derivative
of `|f|²` is a difference of two squares.

If `ξ` is also zero at the nuclei, a solution has all these derivatives. So its density is smooth
near every point that is not a nucleus (`HasH2Laplacian.contDiffOn_density`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Real

public section

namespace MolecularGround

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ξ φ : R3 → ℝ}
  {c : Fin 3} {j : Fin n} {f h : Config n → F} {g : Fin n × Fin 3 → Config n → F}

lemma HasField.ae_eq [CompleteSpace F] {h' : Config n → F} (hf : HasField ξ c f h)
    (hf' : HasField ξ c f h') : h =ᵐ[volume] h' :=
  ae_eq_of_integral_contDiff_smul_eq (hf.memLp_field.locallyIntegrable one_le_two)
    (hf'.memLp_field.locallyIntegrable one_le_two) fun η h1 h2 => by
      rw [← neg_inj, ← hf.weak η ⟨h1, h2⟩, ← hf'.weak η ⟨h1, h2⟩]

/-- The integral of `φ(x_j) |f|²` against a wave. -/
@[expose] noncomputable def waveIntegral (j : Fin n) (φ : R3 → ℝ) (f : Config n → F) (κ : R3) (θ : ℝ) : ℝ :=
  ∫ x, wave κ θ (pos x j) * φ (pos x j) * ‖f x‖ ^ 2

lemma IsTest.wave_mul (hφ : IsTest φ) (κ : R3) (θ : ℝ) : IsTest fun y => wave κ θ y * φ y :=
  ⟨(contDiff_wave κ θ).mul hφ.smooth, hφ.compact.mul_left⟩

omit [InnerProductSpace ℝ F] in
lemma integrable_wave (hφ : IsTest φ) (hf : MemLp f 2 volume) (κ : R3) (θ : ℝ) (j : Fin n) :
    Integrable fun x => wave κ θ (pos x j) * φ (pos x j) * ‖f x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := (hφ.wave_mul κ θ).compact.exists_bound_of_continuous
    (hφ.wave_mul κ θ).smooth.continuous
  exact (hf.integrable_norm_pow two_ne_zero).bdd_mul
    ((hφ.wave_mul κ θ).smooth.continuous.comp (posL j).continuous).aestronglyMeasurable
    (ae_of_all _ fun x => hC (pos x j))

/-- The derivative of a wave, for one direction. -/
lemma HasField.waveIntegral_succ [CompleteSpace F] (hf : HasH1Gradient f g) (hh : HasField ξ c f h)
    (hξ : IsTest ξ) (hφ : IsTest φ) (h1 : ∀ y ∈ tsupport φ, ξ y = 1) (κ : R3) (θ : ℝ) :
    κ c * waveIntegral j φ f κ (θ + π / 2) = -waveIntegral j (partialDeriv c φ) f κ θ +
      (-(1 / 2) * waveIntegral j φ (fun x => f x + (h x + (1 / 2 : ℝ) •
          ∑ k, partialDeriv c ξ (pos x k) • f x)) κ θ +
        1 / 2 * waveIntegral j φ (fun x => f x + (-1 : ℝ) • (h x + (1 / 2 : ℝ) •
          ∑ k, partialDeriv c ξ (pos x k) • f x)) κ θ) := by
  set h' : Config n → F := fun x => h x + (1 / 2 : ℝ) • ∑ k, partialDeriv c ξ (pos x k) • f x
  have hh' : MemLp h' 2 volume := hh.memLp_field.add ((memLp_finsetSum _ fun k _ =>
    ((hξ.partialDeriv c).isBoundedSmooth_comp_pos k).memLp hf.memLp).const_smul _)
  let ψ : R3 → ℝ := fun y => wave κ θ y * φ y
  have hψ : IsTest ψ := hφ.wave_mul κ θ
  have hψ' : ∀ y, partialDeriv c ψ y =
      κ c * (wave κ (θ + π / 2) y * φ y) + wave κ θ y * partialDeriv c φ y := fun y => by
    have h2 := partialDeriv_mul ((contDiff_wave κ θ).differentiable (by simp) y)
      (hφ.smooth.differentiable (by simp) y) c
    rw [partialDeriv_wave] at h2
    rw [h2]
    ring
  have hψ1 : ∀ y, ξ y * partialDeriv c ψ y = partialDeriv c ψ y := fun y => by
    by_cases hy : y ∈ tsupport φ
    · rw [h1 y hy, one_mul]
    · rw [partialDeriv_eq_zero_of_notMem (isClosed_tsupport φ) (fun z hz => by
        simp only [ψ, image_eq_zero_of_notMem_tsupport hz, mul_zero]) c y hy, mul_zero]
  -- integration by parts for every electron
  let a : Fin n → Config n → ℝ := fun k x => ξ (pos x k) * ψ (pos x j)
  have hξb := fun k => hξ.isBoundedSmooth_comp_pos (n := n) k
  have hψb := hψ.isBoundedSmooth_comp_pos (n := n) j
  obtain ⟨A, hA⟩ := hψb.bounded
  obtain ⟨A', hA'⟩ := hψb.bounded_deriv
  have ha' : ∀ k x, partialDeriv (k, c) (a k) x =
      partialDeriv c ξ (pos x k) * ψ (pos x j) +
        if k = j then partialDeriv c ψ (pos x j) else 0 := fun k x => by
    have h2 := partialDeriv_mul ((hξb k).smooth.differentiable (by simp) x)
      (hψb.smooth.differentiable (by simp) x) (k, c)
    rw [partialDeriv_comp_pos hξ.smooth, partialDeriv_comp_pos hψ.smooth] at h2
    simp only [ite_true] at h2
    refine h2.trans ?_
    by_cases hk : k = j
    · subst hk
      simp only [ite_true, hψ1]
      ring
    · simp only [hk, ite_false]
      ring
  have h2 : ∀ k, ∫ x, partialDeriv (k, c) (a k) x * ‖f x‖ ^ 2 =
      -(2 * ∫ x, a k x * ⟪g (k, c) x, f x⟫_ℝ) := fun k => by
    obtain ⟨B, hB⟩ := (hξb k).bounded
    obtain ⟨B', hB'⟩ := (hξb k).bounded_deriv
    refine hf.integral_partialDeriv_mul_sq ((hξb k).smooth.mul hψb.smooth) (k, c)
      (C := B * A + (B' * A + B * A')) fun x _ => ?_
    have hB0 := (abs_nonneg _).trans (hB x)
    have hB0' := (abs_nonneg _).trans (hB' (k, c) x)
    have hA0 := (abs_nonneg _).trans (hA x)
    have hA0' := (abs_nonneg _).trans (hA' (k, c) x)
    have h3 := partialDeriv_mul ((hξb k).smooth.differentiable (by simp) x)
      (hψb.smooth.differentiable (by simp) x) (k, c)
    constructor
    · rw [abs_mul]
      nlinarith [mul_le_mul (hB x) (hA x) (abs_nonneg _) hB0, mul_nonneg hB0' hA0,
        mul_nonneg hB0 hA0']
    · rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul (hB x) (hA' (k, c) x) (abs_nonneg _) hB0,
        mul_le_mul (hB' (k, c) x) (hA x) (abs_nonneg _) hB0', mul_nonneg hB0 hA0]
  -- the sum over the electrons
  have hf2 := hf.memLp.integrable_norm_pow two_ne_zero
  have hbdd : ∀ {b : Config n → ℝ} {C : ℝ} {w : Config n → ℝ}, Continuous b → (∀ x, |b x| ≤ C) →
      Integrable w → Integrable fun x => b x * w x := fun hb hC hw =>
    hw.bdd_mul hb.aestronglyMeasurable (ae_of_all _ hC)
  have iP : ∀ k, Integrable fun x =>
      partialDeriv c ξ (pos x k) * (ψ (pos x j) * ‖f x‖ ^ 2) := fun k =>
    hbdd ((hξ.partialDeriv c).isBoundedSmooth_comp_pos k).smooth.continuous
      ((hξ.partialDeriv c).isBoundedSmooth_comp_pos k).bounded.choose_spec
      (hbdd hψb.smooth.continuous hA hf2)
  have iQ : Integrable fun x : Config n => partialDeriv c ψ (pos x j) * ‖f x‖ ^ 2 :=
    hbdd ((hψ.partialDeriv c).isBoundedSmooth_comp_pos j).smooth.continuous
      ((hψ.partialDeriv c).isBoundedSmooth_comp_pos j).bounded.choose_spec hf2
  have iR : ∀ k, Integrable fun x => a k x * ⟪g (k, c) x, f x⟫_ℝ := fun k => by
    have h3 := hbdd (hξb k).smooth.continuous (hξb k).bounded.choose_spec
      (hbdd hψb.smooth.continuous hA
        (integrable_inner_of_memLp (hf.memLp_gradient (k, c)) hf.memLp))
    exact h3.congr (ae_of_all _ fun x => by simp only [a]; ring)
  have ih : Integrable fun x => ψ (pos x j) * ⟪h x, f x⟫_ℝ :=
    hbdd hψb.smooth.continuous hA (integrable_inner_of_memLp hh.memLp_field hf.memLp)
  have h3 : ∀ k, (∫ x, partialDeriv c ξ (pos x k) * (ψ (pos x j) * ‖f x‖ ^ 2)) +
      (if k = j then ∫ x : Config n, partialDeriv c ψ (pos x j) * ‖f x‖ ^ 2 else 0) =
        -(2 * ∫ x, a k x * ⟪g (k, c) x, f x⟫_ℝ) := fun k => by
    rw [← h2 k]
    simp only [ha']
    split_ifs
    · rw [← integral_add (iP k) iQ]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    · rw [add_zero]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h4 : ∑ k, ∫ x, a k x * ⟪g (k, c) x, f x⟫_ℝ = ∫ x, ψ (pos x j) * ⟪h x, f x⟫_ℝ := by
    rw [← integral_finsetSum _ fun k _ => iR k]
    refine integral_congr_ae ?_
    filter_upwards [hh.ae_eq (hf.hasField hξ c)] with x hx
    rw [hx, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a, real_inner_smul_left]
    ring
  have h5 := Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset (Fin n))) fun k _ => h3 k
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, Finset.sum_neg_distrib,
    ← Finset.mul_sum, h4, ← integral_finsetSum _ fun k _ => iP k] at h5
  simp only [Finset.mem_univ, ite_true] at h5
  -- both sides
  have h6 : κ c * waveIntegral j φ f κ (θ + π / 2) + waveIntegral j (partialDeriv c φ) f κ θ =
      ∫ x : Config n, partialDeriv c ψ (pos x j) * ‖f x‖ ^ 2 := by
    rw [waveIntegral, waveIntegral, ← integral_const_mul, ← integral_add
      ((integrable_wave hφ hf.memLp κ _ j).const_mul _)
      (integrable_wave (hφ.partialDeriv c) hf.memLp κ θ j)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [hψ']; ring)
  have h7 : -(1 / 2) * waveIntegral j φ (fun x => f x + h' x) κ θ +
      1 / 2 * waveIntegral j φ (fun x => f x + (-1 : ℝ) • h' x) κ θ =
        -(2 * ∫ x, ψ (pos x j) * ⟪h x, f x⟫_ℝ) -
          ∫ x, ∑ k, partialDeriv c ξ (pos x k) * (ψ (pos x j) * ‖f x‖ ^ 2) := by
    have i1 : Integrable fun x => -(1 / 2) *
        (wave κ θ (pos x j) * φ (pos x j) * ‖f x + h' x‖ ^ 2) :=
      (integrable_wave hφ (hf.memLp.add hh') κ θ j).const_mul _
    have i2 : Integrable fun x => 1 / 2 *
        (wave κ θ (pos x j) * φ (pos x j) * ‖f x + (-1 : ℝ) • h' x‖ ^ 2) :=
      (integrable_wave hφ (hf.memLp.add (hh'.const_smul (-1 : ℝ))) κ θ j).const_mul _
    have i3 : Integrable fun x => -(2 * (ψ (pos x j) * ⟪h x, f x⟫_ℝ)) := (ih.const_mul 2).neg
    rw [waveIntegral, waveIntegral, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_neg, ← integral_add i1 i2,
      ← integral_sub i3 (integrable_finsetSum _ fun k _ => iP k)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h8 : ⟪f x, h' x⟫_ℝ = ⟪h x, f x⟫_ℝ + 1 / 2 * ∑ k, partialDeriv c ξ (pos x k) *
        ‖f x‖ ^ 2 := by
      simp only [h', inner_add_right, real_inner_smul_right, inner_sum,
        real_inner_self_eq_norm_sq, real_inner_comm (h x)]
    simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, h8, ← Finset.sum_mul, ψ]
    norm_num
    ring
  linarith [h5, h6, h7]

/-- **Integrals against waves.** They decay by one more power for every derivative along the
fields. -/
theorem IsFieldRegular.exists_wave_le [CompleteSpace F] (hξ : IsTest ξ) (j : Fin n) :
    ∀ (m : ℕ) {f : Config n → F} {φ : R3 → ℝ}, IsFieldRegular ξ 1 m f → IsTest φ →
      (∀ y ∈ tsupport φ, ξ y = 1) →
        ∃ C, ∀ κ θ, size κ ^ m * |waveIntegral j φ f κ θ| ≤ C
  | 0, f, φ, hf, hφ, _ => by
    obtain ⟨C, hC⟩ := hφ.compact.exists_bound_of_continuous hφ.smooth.continuous
    refine ⟨∫ x, C * ‖f x‖ ^ 2, fun κ θ => ?_⟩
    rw [pow_zero, one_mul, ← Real.norm_eq_abs, waveIntegral]
    refine norm_integral_le_of_norm_le (g := fun x => C * ‖f x‖ ^ 2)
      ((hf.isSobolev.memLp.integrable_norm_pow two_ne_zero).const_mul C) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖f x‖)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le _ _ _)).trans (hC _)
  | m + 1, f, φ, hf, hφ, h1 => by
    obtain ⟨g, hg, -⟩ := hf.isSobolev
    have key : ∀ c, ∃ C, ∀ κ θ, size κ ^ m * (|κ c| * |waveIntegral j φ f κ θ|) ≤ C := fun c => by
      obtain ⟨h, hh, hh'⟩ := hf.2 c
      have h2 := hh'.add hξ ((IsFieldRegular.sum hξ Finset.univ fun k _ =>
        hf.of_succ.pos_mul hξ (hξ.partialDeriv c) k).const_smul (1 / 2 : ℝ))
      obtain ⟨C₁, hC₁⟩ := exists_wave_le hξ j m hf.of_succ (hφ.partialDeriv c) fun y hy =>
        h1 y (tsupport_partialDeriv φ c hy)
      obtain ⟨C₂, hC₂⟩ := exists_wave_le hξ j m (hf.of_succ.add hξ h2) hφ h1
      obtain ⟨C₃, hC₃⟩ := exists_wave_le hξ j m (hf.of_succ.add hξ (h2.const_smul (-1))) hφ h1
      refine ⟨C₁ + (1 / 2 * C₂ + 1 / 2 * C₃), fun κ θ => ?_⟩
      have h3 := hh.waveIntegral_succ (j := j) hg hξ hφ h1 κ (θ - π / 2)
      rw [sub_add_cancel] at h3
      rw [← abs_mul, h3]
      have h4 := pow_nonneg (size_nonneg κ) m
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl
        (abs_add_le _ _))) h4).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hC₁ κ (θ - π / 2), hC₂ κ (θ - π / 2), hC₃ κ (θ - π / 2)]
    choose C hC using key
    refine ⟨∑ c, C c, fun κ θ => ?_⟩
    calc _ = ∑ c, size κ ^ m * (|κ c| * |waveIntegral j φ f κ θ|) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, pow_succ, mul_assoc]
          rfl
      _ ≤ _ := Finset.sum_le_sum fun c _ => hC c κ θ

/-- **The density of a solution is smooth off the nuclei.** -/
theorem HasH2Laplacian.contDiffOn_density [CompleteSpace F] {mol : Molecule} {E : ℝ}
    {u : Config (n + 1) → F} {g : Fin (n + 1) × Fin 3 → Config (n + 1) → F}
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) {ρ : R3 → ℝ}
    (hρ : Continuous ρ) (hu : ρ =ᵐ[volume] densityOf u) :
    ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ := by
  intro x₀ hx₀
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 (Set.finite_range mol.position).isClosed.isOpen_compl
    x₀ hx₀
  obtain ⟨ξ, hξ, -, hξ1, hξ0⟩ := exists_position_cutoff x₀ (half_pos hr)
  obtain ⟨φ, hφ, -, hφ1, hφ0⟩ := exists_position_cutoff x₀ (r := r / 8) (by positivity)
  have h0 : ∀ a, ξ (mol.position a) = 0 := fun a => by
    by_contra ha
    exact hr' (mem_ball_iff_norm.2 ((hξ0 _ ha).trans_eq (by ring))) ⟨a, rfl⟩
  have h1 : ∀ y ∈ tsupport φ, ξ y = 1 := fun y hy => by
    have h2 : tsupport φ ⊆ Metric.closedBall x₀ (r / 4) :=
      closure_minimal (fun y hy => mem_closedBall_iff_norm.2
        ((hφ0 y hy).le.trans_eq (by ring))) Metric.isClosed_closedBall
    exact hξ1 y ((mem_closedBall_iff_norm.1 (h2 hy)).trans_lt (by linarith))
  have h2 : ContDiff ℝ ∞ fun y => φ y * ρ y := by
    refine contDiff_of_waves (hφ.smooth.continuous.mul hρ) hφ.compact.mul_right fun m => ?_
    choose C hC using fun j =>
      (h.isFieldRegular hξ h0 m).of_succ_left.exists_wave_le hξ j m hφ h1
    refine ⟨∑ j, C j, fun κ θ => ?_⟩
    have h3 : ∫ y, wave κ θ y * (φ y * ρ y) = ∑ j, waveIntegral j φ u κ θ := by
      refine Eq.trans ?_ (integral_mul_onePoint (φ := fun y => wave κ θ y * φ y)
        (f := fun _ x => ‖u x‖ ^ 2) fun j => integrable_wave hφ h.hasH1Gradient.memLp κ θ j).2
      refine integral_congr_ae ?_
      filter_upwards [hu] with y hy
      rw [hy, mul_assoc]
      rfl
    rw [h3]
    calc _ ≤ size κ ^ m * ∑ j, |waveIntegral j φ u κ θ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (size_nonneg κ) m)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hC j κ θ
  refine (h2.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : 0 < r / 8)] with y hy
  rw [hφ1 y (mem_ball_iff_norm.1 hy), one_mul]

end MolecularGround
