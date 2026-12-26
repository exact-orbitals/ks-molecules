module

public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.Factors
public import MolecularGround.Proofs.StayingEstimate
public import MolecularGround.Statements.Expansion

/-!
# The estimate off the kernel

The weight `F = λ (N - √N)` with `N = (1 + ∑ⱼ |yⱼ|⁴)^{1/4}` is convex, and `F''[∇F, ∇F]` is at
least a multiple of `N^{-3/2}` where `N ≥ 2`. The repulsion of the electrons has the good sign for
this weight, and the force of the nuclei is of the order `N⁻²`. So the weighted inequality bounds
`e^F v` by `e^F (H - L) v` and by `v` on a ball (`exists_weight_estimate`). The energy `L` plays no
role in the sign. With local compactness, a bounded sequence with residuals that tend to zero has a
limit, and it is a localized solution (`exists_localized_limit`). This gives both parts of
`KernelEstimate`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {q : ℕ}

/-- The second derivative of the weight along a vector. -/
lemma secondAlong_quarticWeight_nonneg {lam : ℝ} (hlam : 0 < lam) (y w : Config q) :
    0 ≤ secondAlong (quarticWeight lam) y w := by
  have h1 := (quarticSlope_mem hlam (one_le_quarticNorm y)).1
  rw [(quarticWeight_deriv lam y w).2]
  exact add_nonneg (by have := quarticNorm_pos y; positivity)
    (mul_nonneg (by linarith) (secondAlong_quarticNorm_nonneg y w))

lemma gradient_quarticWeight (lam : ℝ) (y : Config q) :
    ∇ (quarticWeight lam) y = quarticSlope lam (quarticNorm y) • ∇ quarticNorm y := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left, (quarticWeight_deriv lam y w).1, real_inner_smul_left,
    inner_gradient_left]

/-- The derivatives of the weight. -/
lemma exists_quarticWeight_bound (q : ℕ) (lam : ℝ) {k : ℕ} (hk : k ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : Config q, ‖iteratedFDeriv ℝ k (quarticWeight lam) y‖ ≤
      C * quarticNorm y ^ (1 - k : ℝ) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_quarticNorm_bound q 1 hk
  obtain ⟨C₂, hC₂, h2⟩ := exists_quarticNorm_bound q (1 / 2) hk
  refine ⟨|lam| * (C₁ + C₂), by positivity, fun y => ?_⟩
  have hs : ∀ d : ℝ, ContDiff ℝ k fun y : Config q => quarticNorm y ^ d := fun d =>
    (contDiff_quarticNorm_rpow d).of_le (by exact_mod_cast le_top)
  have h3 : quarticWeight (q := q) lam =
      lam • ((fun y => quarticNorm y ^ (1 : ℝ)) - fun y => quarticNorm y ^ (1 / 2 : ℝ)) := by
    ext y
    simp [quarticWeight]
  have h4 : ContDiff ℝ k ((fun y : Config q => quarticNorm y ^ (1 : ℝ)) -
      fun y => quarticNorm y ^ (1 / 2 : ℝ)) := (hs 1).sub (hs _)
  rw [h3, iteratedFDeriv_const_smul_apply h4.contDiffAt,
    iteratedFDeriv_sub_apply (hs 1).contDiffAt (hs _).contDiffAt, norm_smul, Real.norm_eq_abs,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  rw [add_mul]
  refine add_le_add (h1 y) ((h2 y).trans (mul_le_mul_of_nonneg_left ?_ hC₂))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_quarticNorm y) (by linarith)

/-- **The pointwise estimate.** -/
lemma exists_quarticWeight_pointwise (mol : Molecule) (q : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∃ M, IsTameOn Set.univ (quarticWeight (q := q) lam) M) ∧
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Config q → ℂ) (dv : Fin q × Fin 3 → Config q → ℂ), ∀ᵐ y,
      c * quarticNorm y ^ (-(3 / 2) : ℝ) * ‖Real.exp (quarticWeight lam y) • v y‖ ^ 2 ≤
        weightedDensity mol (quarticWeight lam) v dv y +
          C * (1 / quarticNorm y ^ 2 + 1 / quarticNorm y ^ 3 * inverseSquares mol y) *
            ‖Real.exp (quarticWeight lam y) • v y‖ ^ 2 := by
  have hs := contDiff_quarticWeight (q := q) lam
  obtain ⟨B₁, hB₁, hb1⟩ := exists_quarticWeight_bound q lam one_ne_zero
  obtain ⟨B₂, hB₂, hb2⟩ := exists_quarticWeight_bound q lam two_ne_zero
  obtain ⟨B₄, hB₄, hb4⟩ := exists_quarticWeight_bound q lam four_ne_zero
  have hle : ∀ (y : Config q) (k : ℕ), k ≠ 0 → quarticNorm y ^ (1 - k : ℝ) ≤ 1 := fun y k hk =>
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_quarticNorm y) (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      linarith)
  refine ⟨⟨_, isTameOn_of_norm_le hs (B := B₁ + B₂ + B₄) (by positivity) (fun y _ => ?_)
    (fun y _ => ?_) fun y _ => ?_⟩, ?_⟩
  · rw [norm_gradient_eq]
    have := (hb1 y).trans (mul_le_mul_of_nonneg_left (hle y 1 one_ne_zero) hB₁)
    linarith
  · have := (hb2 y).trans (mul_le_mul_of_nonneg_left (hle y 2 two_ne_zero) hB₂)
    linarith
  · have := (hb4 y).trans (mul_le_mul_of_nonneg_left (hle y 4 four_ne_zero) hB₄)
    linarith
  obtain ⟨C₅, hC₅, hnuc⟩ := exists_nuclear_quarticNorm_le mol q hlam.le
  set σ : ℝ := lam / 2 * (1 / (4 * (q + 1))) with hσ
  have hσ0 : 0 < σ := by positivity
  set c : ℝ := lam / 4 * σ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set M : ℝ := (Fintype.card (Fin q × Fin 3) : ℝ) with hM
  refine ⟨c, hc0, 4 * c + M ^ 2 * B₄ + C₅, by positivity, fun v dv => ?_⟩
  filter_upwards [ae_fderiv_coulombEnergy mol (quarticWeight lam)] with y hW
  have hN1 := one_le_quarticNorm y
  have hN0 := quarticNorm_pos y
  have hκ := quarticSlope_mem hlam hN1
  set κ := quarticSlope lam (quarticNorm y) with hκdef
  have hκ0 : 0 < κ := by linarith [hκ.1]
  have hgr := gradient_quarticWeight lam y
  -- The second derivative along the gradient.
  have p1 : c * quarticNorm y ^ (-(3 / 2) : ℝ) ≤
      secondAlong (quarticWeight lam) y (∇ (quarticWeight lam) y) +
        4 * c * (1 / quarticNorm y ^ 2) := by
    rcases le_total 2 (quarticNorm y) with h2 | h2
    · have h3 : fderiv ℝ quarticNorm y (∇ (quarticWeight lam) y) = κ * ‖∇ quarticNorm y‖ ^ 2 := by
        rw [hgr, map_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq, inner_gradient_left]
      have h4 : σ ≤ κ * ‖∇ quarticNorm y‖ ^ 2 :=
        mul_le_mul hκ.1 (le_norm_gradient_quarticNorm h2) (by positivity) hκ0.le
      have h5 := pow_le_pow_left₀ hσ0.le h4 2
      have h6 : lam / 4 * quarticNorm y ^ (-(3 / 2) : ℝ) * σ ^ 2 ≤
          secondAlong (quarticWeight lam) y (∇ (quarticWeight lam) y) := by
        rw [(quarticWeight_deriv lam y _).2, h3]
        exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_add_of_nonneg_right
          (mul_nonneg hκ0.le (secondAlong_quarticNorm_nonneg y _)))
      have h7 : 0 ≤ 4 * c * (1 / quarticNorm y ^ 2) := by positivity
      calc _ = lam / 4 * quarticNorm y ^ (-(3 / 2) : ℝ) * σ ^ 2 := by rw [hc]; ring
        _ ≤ _ := h6.trans (le_add_of_nonneg_right h7)
    · have h3 : quarticNorm y ^ (-(3 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      have h4 : 1 ≤ 4 * (1 / quarticNorm y ^ 2) := by
        rw [mul_one_div, one_le_div (by positivity)]
        nlinarith
      have h5 := secondAlong_quarticWeight_nonneg hlam y (∇ (quarticWeight lam) y)
      nlinarith
  -- The fourth derivatives.
  have p2 : |Δ (Δ (quarticWeight lam)) y| ≤ M ^ 2 * B₄ * (1 / quarticNorm y ^ 2) := by
    refine (abs_bilaplacian_le_norm hs y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb4 y).trans (mul_le_mul_of_nonneg_left ?_ hB₄))
      (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (1 - (4 : ℕ) : ℝ) ≤ -(2 : ℕ))).trans (le_of_eq ?_)
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  -- The force.
  have p3 : fderiv ℝ mol.coulombEnergy y (∇ (quarticWeight lam) y) ≤
      C₅ * (1 / quarticNorm y ^ 2 + 1 / quarticNorm y ^ 3 * inverseSquares mol y) := by
    rw [hW]
    have h1 : nuclearForce mol (quarticWeight lam) y ≤
        C₅ * (1 / quarticNorm y ^ 2 + 1 / quarticNorm y ^ 3 * inverseSquares mol y) := by
      rw [nuclearForce, hgr]
      exact hnuc y κ hκ0.le hκ.2
    refine (sub_le_self _ (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)).trans h1
    split_ifs
    · refine mul_nonneg (by positivity) ?_
      have h2 : ∀ i, pos (∇ (quarticWeight lam) y) i =
          (κ * (‖pos y i‖ ^ 2 / quarticNorm y ^ 3)) • pos y i := fun i => by
        rw [hgr, pos_smul, pos_gradient_quarticNorm, smul_smul]
      rw [h2, h2]
      have mono : ∀ y' z : R3, ‖z‖ ≤ ‖y'‖ → κ * (‖z‖ ^ 2 / quarticNorm y ^ 3) * ‖z‖ ≤
          κ * (‖y'‖ ^ 2 / quarticNorm y ^ 3) * ‖y'‖ := fun y' z h => by gcongr
      exact radial_inner_nonneg (by positivity) (by positivity) (mono _ _) (mono _ _)
    · exact le_rfl
  -- The sum.
  set u : ℂ := Real.exp (quarticWeight lam y) • v y with hu
  have p4 : 0 ≤ hessianForm (quarticWeight lam) y
      (fun i => weightedGradient (quarticWeight lam) v dv i y) := by
    rw [hessianForm_eq hs]
    exact add_nonneg (secondAlong_quarticWeight_nonneg hlam _ _)
      (secondAlong_quarticWeight_nonneg hlam _ _)
  have p5 := (abs_le.1 p2).2
  have p6 : 0 ≤ (4 * c + M ^ 2 * B₄) * (1 / quarticNorm y ^ 3 * inverseSquares mol y) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (inverseSquares_nonneg mol y))
  have p7 : 0 ≤ M ^ 2 * B₄ * (1 / quarticNorm y ^ 2) := by positivity
  have k3 : c * quarticNorm y ^ (-(3 / 2) : ℝ) ≤ weightPotential (quarticWeight lam) y -
      fderiv ℝ mol.coulombEnergy y (∇ (quarticWeight lam) y) +
      (4 * c + M ^ 2 * B₄ + C₅) *
        (1 / quarticNorm y ^ 2 + 1 / quarticNorm y ^ 3 * inverseSquares mol y) := by
    rw [weightPotential_eq hs]
    linarith
  have k4 := mul_le_mul_of_nonneg_right k3 (sq_nonneg ‖u‖)
  rw [weightedDensity]
  rw [add_mul, sub_mul] at k4
  linarith

/-- The weight with the factor `N^{-3/2}` is larger than every weight `e^{dN}` with a smaller `d`.
-/
lemma exp_quarticNorm_le {d lam : ℝ} (hd : d < lam) (y : Config q) :
    Real.exp (d * quarticNorm y) ^ 2 ≤ Real.exp ((2 * lam + 3) ^ 2 / (8 * (lam - d))) *
      quarticNorm y ^ (-(3 / 2) : ℝ) * Real.exp (quarticWeight lam y) ^ 2 := by
  have hN := quarticNorm_pos y
  have hd0 : 0 < lam - d := by linarith
  set s := quarticNorm y ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = quarticNorm y := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have h3 : Real.log (quarticNorm y) ≤ 2 * s := by
    rw [← hs2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  have h5 : quarticWeight lam y = lam * (quarticNorm y - s) := rfl
  have h6 : (2 * lam + 3) * s - 2 * (lam - d) * s ^ 2 ≤ (2 * lam + 3) ^ 2 / (8 * (lam - d)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2 * lam + 3 - 4 * (lam - d) * s)]
  rw [Real.rpow_def_of_pos hN, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add, h5]
  refine Real.exp_le_exp.2 ?_
  rw [hs2] at h6
  push_cast
  linarith

/-- The constants of the weighted estimate. -/
private lemma weight_algebra {c S J I0 I2 C H A P T : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (hJ : 0 ≤ J)
    (hI : 0 ≤ I0) (hK : 0 ≤ C * (1 + H * A)) (hCHA : 0 ≤ C * H * A) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (k1 : c * I0 ≤ S + C * (I2 + H * (A * (I2 + S))))
    (k2 : I2 ≤ c / (2 * (C * (1 + H * A) + 1)) * I0 + T * J) :
    P * I0 ≤ P * (2 / c) * ((1 + C * H * A) + C * (1 + H * A) * T) * (S + J) := by
  have h3 := mul_le_mul_of_nonneg_left k2 hK
  have h4 : C * (1 + H * A) * (c / (2 * (C * (1 + H * A) + 1))) ≤ c / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hI
  have h6 : I0 ≤ 2 / c * ((1 + C * H * A) * S + C * (1 + H * A) * T * J) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : 0 ≤ (1 + C * H * A) * J := by positivity
  have h8 : 0 ≤ C * (1 + H * A) * T * S := by positivity
  calc P * I0 ≤ P * (2 / c * (((1 + C * H * A) + C * (1 + H * A) * T) * (S + J))) :=
        mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left (by linarith)
          (by positivity))) hP
    _ = _ := by ring

/-- **The weighted estimate.** A weight `e^{d''N}` on `(H - L) v` gives every smaller weight on `v`,
up to the norm of `v` on a ball. -/
theorem exists_weight_estimate (hWI : WeightedIdentity) (mol : Molecule) (q : ℕ) (L : ℝ)
    {d' d'' : ℝ} (h0 : 0 ≤ d') (hd : d' < d'') : ∃ R C : ℝ, 0 ≤ C ∧
      ∀ (v lv : Config q → ℂ) (dv : Fin q × Fin 3 → Config q → ℂ), HasH2Laplacian v dv lv →
        MemLp (fun y => Real.exp (d'' * quarticNorm y) • v y) 2 volume →
        MemLp (fun y => Real.exp (d'' * quarticNorm y) • mol.shifted L v lv y) 2 volume →
        MemLp (fun y => Real.exp (d' * quarticNorm y) • v y) 2 volume ∧
        ∫ y, ‖Real.exp (d' * quarticNorm y) • v y‖ ^ 2 ≤
          C * ((∫ y, ‖Real.exp (d'' * quarticNorm y) • mol.shifted L v lv y‖ ^ 2) +
            ∫ y in Metric.ball 0 R, ‖v y‖ ^ 2) := by
  set lam : ℝ := (d' + d'') / 2 with hlam
  have hlam0 : 0 < lam := by linarith
  have hd' : d' < lam := by linarith
  have hlam2 : lam ≤ d'' := by linarith
  set F : Config q → ℝ := quarticWeight lam with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_quarticWeight lam
  obtain ⟨⟨M, hM⟩, c, hc, C, hC, hpt⟩ := exists_quarticWeight_pointwise mol q hlam0
  obtain ⟨B, hB, hb⟩ := exists_quarticWeight_bound q lam one_ne_zero
  obtain ⟨A, hA, hen⟩ := exists_energy_add mol q L B
  set e : Division q 0 q := Equiv.emptySum (Fin 0) (Fin q) with he
  have hst : ∀ y : Config q, e.staying y = y := fun y => rfl
  obtain ⟨hℓs, hℓ⟩ := logWeight_spec e
  simp only [hst] at hℓs hℓ
  set ℓ : Config q → ℝ := fun y => -(3 / 2) * Real.log (quarticNorm y) with hℓdef
  set H : ℝ := q * mol.numNuclei * 4 with hH
  have hH0 : 0 ≤ H := by positivity
  set K : ℝ := C * (1 + H * A) with hK
  have hK0 : 0 ≤ K := by positivity
  set ε : ℝ := c / (2 * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  set R₁ : ℝ := (1 / ε) ^ 2 with hR₁
  set R : ℝ := (q + 1) * R₁ + 1 with hR
  set P : ℝ := Real.exp ((2 * lam + 3) ^ 2 / (8 * (lam - d'))) with hP
  set Q : ℝ := P * (2 / c) * ((1 + C * H * A) + K * Real.exp (2 * (lam * R₁))) with hQ
  refine ⟨R, Q, by positivity, fun v lv dv hv h1 h2 => ?_⟩
  have hvm := hv.hasH1Gradient.memLp.aestronglyMeasurable
  have hFle : ∀ y, F y ≤ lam * quarticNorm y := fun y => by
    have h3 : 0 ≤ quarticNorm y ^ (1 / 2 : ℝ) := by have := quarticNorm_pos y; positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hlam0.le
  have hexp : ∀ {s t : ℝ}, s ≤ t → ∀ z : ℂ, ‖Real.exp s • z‖ ≤ ‖Real.exp t • z‖ := by
    intro s t hst z
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hst) (norm_nonneg _)
  have hF2 : ∀ y, F y ≤ d'' * quarticNorm y := fun y =>
    (hFle y).trans (mul_le_mul_of_nonneg_right hlam2 (quarticNorm_pos y).le)
  have hcN := contDiff_quarticNorm (q := q) |>.continuous
  have hu : MemLp (fun y => Real.exp (F y) • v y) 2 volume :=
    h1.mono ((Real.continuous_exp.comp hFs.continuous).aestronglyMeasurable.smul hvm)
      (ae_of_all _ fun y => hexp (hF2 y) _)
  have hS : MemLp (fun y => Real.exp (F y) • mol.shifted L v lv y) 2 volume :=
    h2.mono ((Real.continuous_exp.comp hFs.continuous).aestronglyMeasurable.smul
      hv.memLp_shifted.aestronglyMeasurable) (ae_of_all _ fun y => hexp (hF2 y) _)
  set S := ∫ y, ‖Real.exp (d'' * quarticNorm y) • mol.shifted L v lv y‖ ^ 2 with hSdef
  have hSle : ∫ y, ‖Real.exp (F y) • mol.shifted L v lv y‖ ^ 2 ≤ S :=
    integral_mono (hS.integrable_norm_pow two_ne_zero) (h2.integrable_norm_pow two_ne_zero)
      fun y => pow_le_pow_left₀ (norm_nonneg _) (hexp (hF2 y) _) 2
  -- The weighted inequality and the bound for the gradient.
  obtain ⟨hu1, hineq⟩ := weighted_inequality_source hWI hv isClosed_univ (by simp) hM hu hS
  have hdens : Integrable (weightedDensity mol F v dv) :=
    hM.integrable_weightedDensity (by simp) hu1
    (ae_of_all _ fun y hy => absurd (Set.mem_univ y) hy)
  have hdrift : 0 ≤ ∫ y, ‖weightedDrift F v dv y‖ ^ 2 := by positivity
  obtain ⟨hw1, hw2⟩ := hen Set.univ v lv dv F ℓ hv isClosed_univ (by simp) hFs hℓs
    (fun y _ => by
      rw [norm_gradient_eq]
      simpa using hb y) (fun y _ => (hℓ y).1) (fun y _ => (hℓ y).2.1) hu hS
  have hw3 : ∀ y, ‖Real.exp (F y + ℓ y) • v y‖ ^ 2 =
      1 / quarticNorm y ^ 3 * ‖Real.exp (F y) • v y‖ ^ 2 := fun y => by
    rw [← (hℓ y).2.2, Real.exp_add, mul_comm, mul_smul, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  obtain ⟨hh1, hh2⟩ := integral_inverseSquares_le mol e hw1
  simp only [hst] at hh1 hh2
  set u2 : Config q → ℝ := fun y => ‖Real.exp (F y) • v y‖ ^ 2 with hu2
  have hu2i : Integrable u2 := hu.integrable_norm_pow two_ne_zero
  have hu20 : ∀ y, 0 ≤ u2 y := fun y => by positivity
  have hmul : ∀ g : Config q → ℝ, Continuous g → (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
      Integrable fun y => g y * u2 y := fun g hg hg1 =>
    hu2i.bdd_mul hg.aestronglyMeasurable (c := 1) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hg1 y).1]
      exact (hg1 y).2)
  have i0 : Integrable fun y => quarticNorm y ^ (-(3 / 2) : ℝ) * u2 y :=
    hmul _ (contDiff_quarticNorm_rpow _).continuous fun y =>
      ⟨by have := quarticNorm_pos y; positivity,
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_quarticNorm y) (by norm_num)⟩
  have hinv : ∀ (y : Config q) (k : ℕ), 0 ≤ 1 / quarticNorm y ^ k ∧ 1 / quarticNorm y ^ k ≤ 1 :=
    fun y k => by
      have := quarticNorm_pos y
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (one_le_quarticNorm y)
  have i2 : Integrable fun y => 1 / quarticNorm y ^ 2 * u2 y :=
    hmul _ (continuous_const.div (hcN.pow 2) fun y => (pow_pos (quarticNorm_pos y) 2).ne')
      fun y => hinv y 2
  set I0 := ∫ y, quarticNorm y ^ (-(3 / 2) : ℝ) * u2 y with hI0
  set I2 := ∫ y, 1 / quarticNorm y ^ 2 * u2 y with hI2
  have hI20 : 0 ≤ I2 := integral_nonneg fun y => mul_nonneg (hinv y 2).1 (hu20 y)
  -- The norm with the factor `N^{-3/2}`.
  have hw4 : ∫ y, ‖Real.exp (F y + ℓ y) • v y‖ ^ 2 ≤ I2 := by
    refine integral_mono (hw1.memLp.integrable_norm_pow two_ne_zero) i2 fun y => ?_
    simp only [hw3]
    refine mul_le_mul_of_nonneg_right ?_ (hu20 y)
    have := quarticNorm_pos y
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (one_le_quarticNorm y) (by norm_num))
  have k1 : c * I0 ≤ S + C * (I2 + H * (A * (I2 + S))) := by
    have i3 : Integrable fun y => C * (1 / quarticNorm y ^ 2 * u2 y +
        inverseSquares mol y * ‖Real.exp (F y + ℓ y) • v y‖ ^ 2) := (i2.add hh1).const_mul C
    have h3 : c * I0 ≤ (∫ y, weightedDensity mol F v dv y) +
        C * (I2 + ∫ y, inverseSquares mol y * ‖Real.exp (F y + ℓ y) • v y‖ ^ 2) := by
      rw [hI0, hI2, ← integral_const_mul, ← integral_add i2 hh1, ← integral_const_mul,
        ← integral_add hdens i3]
      refine integral_mono_ae (i0.const_mul c) (hdens.add i3) ?_
      filter_upwards [hpt v dv] with y hy
      simp only [hw3]
      calc _ = c * quarticNorm y ^ (-(3 / 2) : ℝ) * u2 y := by ring
        _ ≤ _ := hy
        _ = _ := by simp only [hu2]; ring
    have h4 : ∫ y, inverseSquares mol y * ‖Real.exp (F y + ℓ y) • v y‖ ^ 2 ≤
        H * (A * (I2 + S)) := by
      refine hh2.trans ?_
      calc _ = H * ∑ i, ∫ y, ‖weightedGradient (fun y => F y + ℓ y) v dv i y‖ ^ 2 := by
            rw [hH]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hw2.trans (mul_le_mul_of_nonneg_left
            (add_le_add hw4 hSle) hA)) hH0
    have h5 := mul_le_mul_of_nonneg_left (add_le_add_right h4 I2) hC
    linarith
  -- The factor `N⁻²` is small outside a ball.
  have iv : Integrable (fun y => ‖v y‖ ^ 2) :=
    hv.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have k2 : I2 ≤ ε * I0 + Real.exp (2 * (lam * R₁)) * ∫ y in Metric.ball 0 R, ‖v y‖ ^ 2 := by
    rw [← integral_indicator measurableSet_ball, hI0, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i0.const_mul ε) ((iv.indicator measurableSet_ball).const_mul _)]
    refine integral_mono i2 ((i0.const_mul ε).add ((iv.indicator measurableSet_ball).const_mul _))
      fun y => ?_
    have hN := quarticNorm_pos y
    rcases le_total R₁ (quarticNorm y) with h3 | h3
    · have h4 := mul_le_mul_of_nonneg_right (inverse_sq_le hε0 h3 hN) (hu20 y)
      have h5 : 0 ≤ Real.exp (2 * (lam * R₁)) *
          (Metric.ball (0 : Config q) R).indicator (fun y => ‖v y‖ ^ 2) y :=
        mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => by positivity) _)
      linarith
    · have h4 : y ∈ Metric.ball (0 : Config q) R := by
        rw [mem_ball_zero_iff]
        have h5 := norm_le_quarticNorm y
        have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ q + 1)
        linarith
      have h5 : 0 ≤ ε * (quarticNorm y ^ (-(3 / 2) : ℝ) * u2 y) := by
        have := hu20 y
        positivity
      have h6 : u2 y ≤ Real.exp (2 * (lam * R₁)) * ‖v y‖ ^ 2 := by
        have h7 := hexp ((hFle y).trans (mul_le_mul_of_nonneg_left h3 hlam0.le)) (v y)
        refine (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans (le_of_eq ?_)
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        push_cast
        rfl
      have h8 := mul_le_mul_of_nonneg_right (hinv y 2).2 (hu20 y)
      simp only [Set.indicator_of_mem h4]
      linarith
  -- Comparison of the weights.
  have hdle : ∀ y : Config q, d' * quarticNorm y ≤ d'' * quarticNorm y := fun y =>
    mul_le_mul_of_nonneg_right hd.le (quarticNorm_pos y).le
  have hd1 : MemLp (fun y => Real.exp (d' * quarticNorm y) • v y) 2 volume :=
    h1.mono ((Real.continuous_exp.comp (hcN.const_mul d')).aestronglyMeasurable.smul hvm)
      (ae_of_all _ fun y => hexp (hdle y) _)
  have k3 : ∫ y, ‖Real.exp (d' * quarticNorm y) • v y‖ ^ 2 ≤ P * I0 := by
    rw [hI0, ← integral_const_mul]
    refine integral_mono (hd1.integrable_norm_pow two_ne_zero) (i0.const_mul P) fun y => ?_
    have h3 := exp_quarticNorm_le hd' y
    simp only [hu2, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  refine ⟨hd1, k3.trans ?_⟩
  have hS0 : 0 ≤ S := by positivity
  set J := ∫ y in Metric.ball 0 R, ‖v y‖ ^ 2 with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hI00 : 0 ≤ I0 := integral_nonneg fun y =>
    mul_nonneg (by have := quarticNorm_pos y; positivity) (hu20 y)
  exact weight_algebra hc hS0 hJ0 hI00 hK0 (by positivity) (Real.exp_pos _).le (Real.exp_pos _).le
    k1 k2

/-! ## The space of localized solutions -/

section Solutions

variable {mol : Molecule} {L : ℝ} {w w' : Config q → ℂ}

lemma IsLocalizedSolution.congr_ae (h : IsLocalizedSolution mol L w) (hw : w =ᵐ[volume] w') :
    IsLocalizedSolution mol L w' := by
  obtain ⟨g, hg⟩ := h.memH1
  obtain ⟨b, hb, hbw⟩ := h.decay
  refine ⟨⟨g, hg.congr_ae hw.symm⟩, fun η hη => ?_, b, hb,
    hbw.ae_eq (hw.mono fun y hy => by simp only [hy])⟩
  rw [← h.equation η hη]
  exact integral_congr_ae (hw.mono fun y hy => by simp only [hy])

lemma memLp_hamiltonian {η : Config q → ℝ} (hη : IsTest η) :
    MemLp (fun x => mol.hamiltonian η x - L * η x) 2 volume :=
  ((hη.laplacian.memLp.const_mul (-(1 / 2))).add
    hη.hasH1Gradient.memLp_coulombEnergy_smul).sub (hη.memLp.const_mul L)

lemma IsLocalizedSolution.add (h : IsLocalizedSolution mol L w)
    (h' : IsLocalizedSolution mol L w') : IsLocalizedSolution mol L fun y => w y + w' y := by
  obtain ⟨g, hg⟩ := h.memH1
  obtain ⟨g', hg'⟩ := h'.memH1
  obtain ⟨b, hb, hbw⟩ := h.decay
  obtain ⟨b', hb', hbw'⟩ := h'.decay
  have hle : ∀ {c : ℝ} {v : Config q → ℂ}, MemLp v 2 volume → min b b' ≤ c →
      MemLp (fun y => Real.exp (c * ‖y‖) • v y) 2 volume →
      MemLp (fun y => Real.exp (min b b' * ‖y‖) • v y) 2 volume := fun {c v} hv hc h1 => by
    refine h1.mono ((by fun_prop : Continuous fun y : Config q =>
      Real.exp (min b b' * ‖y‖)).aestronglyMeasurable.smul hv.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  refine ⟨⟨_, hg.add hg'⟩, fun η hη => ?_, min b b', lt_min hb hb', ?_⟩
  · simp only [smul_add]
    rw [integral_add (L2Limit.integrable_smul (memLp_hamiltonian hη) hg.memLp)
      (L2Limit.integrable_smul (memLp_hamiltonian hη) hg'.memLp), h.equation η hη,
      h'.equation η hη, add_zero]
  · simp only [smul_add]
    exact (hle hg.memLp (min_le_left _ _) hbw).add (hle hg'.memLp (min_le_right _ _) hbw')

lemma IsLocalizedSolution.const_mul (h : IsLocalizedSolution mol L w) (c : ℂ) :
    IsLocalizedSolution mol L fun y => c * w y := by
  obtain ⟨g, hg⟩ := h.memH1
  obtain ⟨b, hb, hbw⟩ := h.decay
  refine ⟨⟨_, hg.clm (ContinuousLinearMap.mul ℝ ℂ c)⟩, fun η hη => ?_, b, hb, ?_⟩
  · simp only [← mul_smul_comm]
    rw [integral_const_mul, h.equation η hη, mul_zero]
  · simp only [← mul_smul_comm]
    exact hbw.const_mul c

/-- The localized solutions for the energy `L` as a subspace of `L²`. -/
def localizedSolutions (mol : Molecule) (q : ℕ) (L : ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (Config q))) where
  carrier := {f | IsLocalizedSolution mol L f}
  add_mem' := fun {f g} hf hg => (IsLocalizedSolution.add hf hg).congr_ae (Lp.coeFn_add f g).symm
  zero_mem' := by
    refine IsLocalizedSolution.congr_ae (w := fun _ => 0) ?_ (Lp.coeFn_zero ..).symm
    refine ⟨⟨fun _ _ => 0, MemLp.zero', fun _ => MemLp.zero', fun η hη i => by simp⟩,
      fun η hη => by simp, 1, one_pos, by simp⟩
  smul_mem' := fun c f hf => (IsLocalizedSolution.const_mul hf c).congr_ae
    (Lp.coeFn_smul c f).symm

end Solutions

/-- **The limit of nearly exact solutions.** -/
lemma exists_localized_limit (hWI : WeightedIdentity) (hLC : LocalCompactness) {mol : Molecule}
    {L d B : ℝ} (hd : 0 < d) {v lv : ℕ → Config q → ℂ} {dv : ℕ → Fin q × Fin 3 → Config q → ℂ}
    (hv : ∀ k, HasH2Laplacian (v k) (dv k) (lv k))
    (hw : ∀ k, MemLp (fun y => Real.exp (d * quarticNorm y) • v k y) 2 volume)
    (hT : ∀ k, MemLp (fun y => Real.exp (d * quarticNorm y) • mol.shifted L (v k) (lv k) y) 2
      volume) (hB : ∀ k, ∫ y, ‖v k y‖ ^ 2 ≤ B)
    (hr : Tendsto (fun k => ∫ y, ‖Real.exp (d * quarticNorm y) • mol.shifted L (v k) (lv k) y‖ ^ 2)
      atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : Config q → ℂ), StrictMono φ ∧ L2Limit Set.univ (fun k => v (φ k)) u ∧
      IsLocalizedSolution mol L u := by
  obtain ⟨R, C, hC, h1⟩ := exists_weight_estimate hWI mol q L (d' := d / 2) (by linarith)
    (by linarith : d / 2 < d)
  obtain ⟨B', hB'⟩ := hr.bddAbove_range
  have hq : (0 : ℝ) < q + 1 := by positivity
  set β : ℝ := d / 2 / (q + 1) with hβ
  have h2 : ∀ k, MemLp (fun y => Real.exp (β * ‖y‖) • v k y) 2 volume ∧
      ∫ y, ‖Real.exp (β * ‖y‖) • v k y‖ ^ 2 ≤ C * (B' + B) := fun k => by
    obtain ⟨h3, h4⟩ := h1 _ _ _ (hv k) (hw k) (hT k)
    have h5 : ∀ y, ‖Real.exp (β * ‖y‖) • v k y‖ ≤ ‖Real.exp (d / 2 * quarticNorm y) • v k y‖ :=
      fun y => by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h6 := mul_le_mul_of_nonneg_left (norm_le_quarticNorm y)
          (by positivity : 0 ≤ β)
        refine h6.trans_eq ?_
        rw [hβ]
        field_simp
    have h6 : MemLp (fun y => Real.exp (β * ‖y‖) • v k y) 2 volume :=
      h3.mono ((by fun_prop : Continuous fun y : Config q =>
        Real.exp (β * ‖y‖)).aestronglyMeasurable.smul
          (hv k).hasH1Gradient.memLp.aestronglyMeasurable) (ae_of_all _ h5)
    refine ⟨h6, (integral_mono (h6.integrable_norm_pow two_ne_zero)
      (h3.integrable_norm_pow two_ne_zero) fun y =>
        pow_le_pow_left₀ (norm_nonneg _) (h5 y) 2).trans (h4.trans ?_)⟩
    refine mul_le_mul_of_nonneg_left (add_le_add (hB' ⟨k, rfl⟩) (le_trans ?_ (hB k))) hC
    exact setIntegral_le_integral ((hv k).hasH1Gradient.memLp.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun y => sq_nonneg _)
  have h3 : Tendsto (fun k => ∫ y, ‖mol.shifted L (v k) (lv k) y‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hr
    refine integral_mono ((hv k).memLp_shifted.integrable_norm_pow two_ne_zero)
      ((hT k).integrable_norm_pow two_ne_zero) fun y => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (by have := quarticNorm_pos y; positivity))
  obtain ⟨φ, u, G, hφ, hu⟩ := hLC.exists_solution mol (κ := Unit) (by positivity : 0 < β)
    (w := fun k _ => v k) (fun k _ => hv k) (fun k _ => h2 k) fun _ => h3
  exact ⟨φ, u (), hφ, (hu ()).1, (hu ()).2.2⟩

/-- The space of localized solutions with a common weight has finite dimension. -/
lemma finiteDimensional_localizedSolutions (hWI : WeightedIdentity) (hLC : LocalCompactness)
    {mol : Molecule} {L b : ℝ} (hb : 0 < b) (h : ∀ w : Config q → ℂ, IsLocalizedSolution mol L w →
      MemLp (fun y => Real.exp (b * quarticNorm y) • w y) 2 volume) :
    FiniteDimensional ℂ (localizedSolutions mol q L) := by
  by_contra hc
  obtain ⟨R, f, -, hf, hsep⟩ := exists_seq_norm_le_one_le_norm_sub hc
  have hn : ∀ v : Lp ℂ 2 (volume : Measure (Config q)), ‖v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 := fun v => by
    rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp v)]
  have hs : ∀ k, IsLocalizedSolution mol L (f k).1 := fun k => (f k).2
  choose g hg using fun k => (hs k).exists_isH2Solution
  obtain ⟨φ, u, hφ, hu, -⟩ := exists_localized_limit hWI hLC (mol := mol) (L := L)
    (B := R ^ 2) hb (fun k => hg k)
    (fun k => h _ (hs k)) (fun k => by simp only [shifted_eq_zero, smul_zero]; exact MemLp.zero')
    (fun k => by
      rw [← hn]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf k) 2)
    (by simp only [shifted_eq_zero, smul_zero, norm_zero]; simp)
  obtain ⟨k, hk⟩ := (hu.tendsto_integral_sq_sub.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists_forall_of_atTop
  have h1 : 1 ≤ ‖(f (φ k)).1 - (f (φ (k + 1))).1‖ :=
    hsep (hφ (Nat.lt_succ_self k)).ne
  have h2 : ‖(f (φ k)).1 - (f (φ (k + 1))).1‖ ^ 2 ≤
      2 * (∫ y, ‖(f (φ k)).1 y - u y‖ ^ 2) + 2 * ∫ y, ‖(f (φ (k + 1))).1 y - u y‖ ^ 2 := by
    rw [hn]
    have h3 := integral_sq_norm_sub_le ((hu.memLp k).sub hu.memLp_limit)
      ((hu.memLp (k + 1)).sub hu.memLp_limit)
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h3
    refine (integral_congr_ae ?_).trans_le h3
    filter_upwards [Lp.coeFn_sub (f (φ k)).1 (f (φ (k + 1))).1] with y hy
    rw [hy, Pi.sub_apply]
  have h3 := hk k le_rfl
  have h4 := hk (k + 1) (Nat.le_succ k)
  nlinarith

/-- Off the localized solutions the norm is bounded by the weighted residual. -/
lemma exists_kernel_bound (hWI : WeightedIdentity) (hLC : LocalCompactness) (mol : Molecule)
    (q : ℕ) (L : ℝ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v lv : Config q → ℂ) (dv : Fin q × Fin 3 → Config q → ℂ), HasH2Laplacian v dv lv →
        MemLp (fun y => Real.exp (d * quarticNorm y) • v y) 2 volume →
        MemLp (fun y => Real.exp (d * quarticNorm y) • mol.shifted L v lv y) 2 volume →
        (∀ w, IsLocalizedSolution mol L w → ∫ y, inner ℂ (w y) (v y) = 0) →
        ∫ y, ‖v y‖ ^ 2 ≤ C * ∫ y, ‖Real.exp (d * quarticNorm y) • mol.shifted L v lv y‖ ^ 2 := by
  by_contra! hc
  choose v lv dv hv hw hT ho hlt using fun k : ℕ => hc (k + 1) (by positivity)
  have hpos : ∀ k, 0 < ∫ y, ‖v k y‖ ^ 2 := fun k => lt_of_le_of_lt (by positivity) (hlt k)
  let c : ℕ → ℝ := fun k => (√(∫ y, ‖v k y‖ ^ 2))⁻¹
  have hc1 : ∀ k, c k ^ 2 * ∫ y, ‖v k y‖ ^ 2 = 1 := fun k => by
    simp only [c, inv_pow, Real.sq_sqrt (hpos k).le]
    exact inv_mul_cancel₀ (hpos k).ne'
  have h1 : ∀ (r : ℝ) (f : Config q → ℂ), ∫ y, ‖r • f y‖ ^ 2 = r ^ 2 * ∫ y, ‖f y‖ ^ 2 :=
    fun r f => by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact integral_const_mul _ _
  have h2 : ∀ k y, mol.shifted L (fun y => c k • v k y) (fun y => c k • lv k y) y =
      c k • mol.shifted L (v k) (lv k) y := fun k y => by
    simp only [Molecule.shifted]
    module
  obtain ⟨φ, u, hφ, hu, hsol⟩ := exists_localized_limit hWI hLC (mol := mol) (L := L)
    (B := 1) hd
    (fun k => (hv k).const_smul (c k))
    (fun k => by simp only [smul_comm _ (c k)]; exact (hw k).const_smul (c k))
    (fun k => by simp only [h2, smul_comm _ (c k)]; exact (hT k).const_smul (c k))
    (fun k => by rw [h1, hc1]) (by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      simp only [h2, smul_comm _ (c k)]
      have h3 := mul_le_mul_of_nonneg_left (hlt k).le (sq_nonneg (c k))
      rw [hc1 k] at h3
      rw [h1, le_div_iff₀ (by positivity)]
      exact (by ring : _ = _).trans_le h3)
  have h3 : ∫ y, ‖u y‖ ^ 2 = 1 := by
    refine tendsto_nhds_unique hu.tendsto_integral_sq ?_
    simp only [h1, hc1]
    exact tendsto_const_nhds
  have h4 : ∀ k, ∫ y, ⟪u y, c (φ k) • v (φ k) y⟫_ℝ = 0 := fun k => by
    have h5 := congrArg Complex.re (ho (φ k) u hsol)
    have h6 : Integrable fun y => inner ℂ (u y) (v (φ k) y) :=
      (L2.integrable_inner (𝕜 := ℂ) (hu.memLp_limit.toLp u)
        ((hv (φ k)).hasH1Gradient.memLp.toLp _)).congr <| by
          filter_upwards [hu.memLp_limit.coeFn_toLp,
            (hv (φ k)).hasH1Gradient.memLp.coeFn_toLp] with y h7 h8
          rw [h7, h8]
    simp only [real_inner_smul_right]
    rw [integral_const_mul]
    refine mul_eq_zero_of_right _ ((integral_congr_ae (ae_of_all _ fun y => ?_)).trans
      ((integral_re h6).trans h5))
    exact (real_inner_eq_re_inner ℂ (u y) (v (φ k) y))
  have h5 := L2Limit.integral_inner (K := Set.univ) (u := fun _ => u) (f := u)
    ⟨fun _ => hu.memLp_limit, hu.memLp_limit, by simp, by simp, by simp⟩ hu
  simp only [h4, real_inner_self_eq_norm_sq, h3] at h5
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h5)

/-- The functions in a subspace of `L²` of finite dimension are combinations of finitely many. -/
lemma exists_finite_span {α : Type*} [MeasureSpace α]
    (S : Submodule ℂ (Lp ℂ 2 (volume : Measure α))) [FiniteDimensional ℂ S] :
    ∃ (N : ℕ) (u : Fin N → Lp ℂ 2 (volume : Measure α)), (∀ j, u j ∈ S) ∧
      ∀ f ∈ S, ∃ c : Fin N → ℂ, f =ᵐ[volume] fun y => ∑ j, c j * u j y := by
  let b := Module.finBasis ℂ S
  refine ⟨_, fun j => (b j).1, fun j => (b j).2, fun f hf => ⟨fun j => b.repr ⟨f, hf⟩ j, ?_⟩⟩
  have h1 : f = ∑ j, b.repr ⟨f, hf⟩ j • (b j).1 := by
    have h2 := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at h2
    exact h2.symm
  conv_lhs => rw [h1]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => b.repr ⟨f, hf⟩ j • (b j).1,
    ae_all_iff.2 fun j => Lp.coeFn_smul (b.repr ⟨f, hf⟩ j) (b j).1] with y h2 h3
  rw [h2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h3 j

/-- **The estimate off the kernel.** -/
theorem kernelEstimate (hWI : WeightedIdentity) (hLC : LocalCompactness) : KernelEstimate := by
  intro mol q L b₀ hb₀ hw
  refine ⟨?_, fun d' d'' h0 hd _ => ?_⟩
  · have := finiteDimensional_localizedSolutions hWI hLC hb₀ hw
    obtain ⟨N, u, hu, hS⟩ := exists_finite_span (localizedSolutions mol q L)
    refine ⟨N, fun j => u j, hu, fun w hw => ?_⟩
    obtain ⟨g, hg⟩ := hw.memH1
    obtain ⟨c, hc⟩ := hS (hg.memLp.toLp w) (hw.congr_ae hg.memLp.coeFn_toLp.symm)
    exact ⟨c, hg.memLp.coeFn_toLp.symm.trans hc⟩
  · obtain ⟨R, C₁, hC₁, h1⟩ := exists_weight_estimate hWI mol q L h0 hd
    obtain ⟨C₂, hC₂, h2⟩ := exists_kernel_bound hWI hLC mol q L (h0.trans_lt hd)
    refine ⟨(√(C₁ * (1 + C₂)) + 1).toNNReal, fun v lv dv hv hvw ho => ?_⟩
    change _ ≤ ENNReal.ofReal (√(C₁ * (1 + C₂)) + 1) * _
    by_cases hT : MemLp (fun y => Real.exp (d'' * quarticNorm y) • mol.shifted L v lv y) 2 volume
    · obtain ⟨h3, h4⟩ := h1 v lv dv hv hvw hT
      have h5 := h2 v lv dv hv hvw hT ho
      have h6 : ∫ y in Metric.ball 0 R, ‖v y‖ ^ 2 ≤ ∫ y, ‖v y‖ ^ 2 :=
        setIntegral_le_integral (hv.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero)
          (ae_of_all _ fun y => sq_nonneg _)
      rw [← toReal_eLpNorm_sq h3, ← toReal_eLpNorm_sq hT] at h4
      rw [← toReal_eLpNorm_sq hT] at h5
      rw [← ENNReal.ofReal_toReal h3.ne, ← ENNReal.ofReal_toReal hT.ne,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set a := (eLpNorm (fun y => Real.exp (d' * quarticNorm y) • v y) 2 volume).toReal
      set s := (eLpNorm (fun y => Real.exp (d'' * quarticNorm y) • mol.shifted L v lv y) 2
        volume).toReal
      have hs : 0 ≤ s := ENNReal.toReal_nonneg
      have h7 : a ^ 2 ≤ (√(C₁ * (1 + C₂)) * s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (h6.trans h5) hC₁]
      refine (abs_le_of_sq_le_sq' h7 (by positivity)).2.trans ?_
      linarith
    · rw [not_lt_top_iff.1 hT, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top

end MolecularGround
