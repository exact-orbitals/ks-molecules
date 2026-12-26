module

public import MolecularGround.Analysis.FastBound
public import MolecularGround.Analysis.HalfDisc

/-!
# The bound for real scales

The averages of the continued function over a patch, with the weight `scaleWeight`, are holomorphic
in the complex scale `κ`. By `IsFastContinuation.exists_turnedWave_bound` they decay like
`exp(-γ|κ|)`, up to a factor in `Re κ`. So at a real scale `x` they gain a power of `S` that is
proportional to `x` (`IsFastContinuation.exists_real_bound`).
-/

open MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {q S D γ ρ : ℝ} {e : ℂ} {y : Config n}

/-- The weight at the complex scale `κ`: the exponential rate `D` and the main part of the power
law. It is holomorphic in `κ`. -/
def scaleWeight (D γ : ℝ) (j : Fin n) (S : ℝ) (κ : ℂ) (y : Config n) : ℂ :=
  Complex.exp (D * S * complexRadius (κ * ‖others j y‖) ‖pos y j‖ -
    γ * κ * (‖others j y‖ / ‖pos y j‖ : ℝ) * (Real.log S - 2 * Complex.log κ))

lemma scaleWeight_mul_atScale (D γ : ℝ) (u : ℝ → Config n → ℂ) {K : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hS : 0 < S) (he : ‖e‖ = 1) (hϑ : 0 < e.re) (hr : 0 < ‖others j y‖) (hs : 0 < ‖pos y j‖) :
    scaleWeight D γ j S (q * e) y * atScale j u (q * e) (S • y) =
      Complex.exp (γ * (q * e) * (‖others j y‖ / ‖pos y j‖ : ℝ) *
        (Real.log (‖others j y‖ / K) + 2 * (e.arg * Complex.I))) *
      turnedWave j D γ e u (K * q ^ 3) (rescale j (q * S) S y) := by
  have h1 : Complex.log (q * e) = Real.log q + e.arg * Complex.I := by
    rw [Complex.log_ofReal_mul hq (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)), Complex.log,
      he, Real.log_one, Complex.ofReal_zero, zero_add]
  have h2 : fastLog j (K * q ^ 3) (rescale j (q * S) S y) = q * (‖others j y‖ / ‖pos y j‖) *
      (Real.log S + Real.log (‖others j y‖ / K) - 2 * Real.log q) := by
    rw [fastLog, others_rescale, pos_rescale_self, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hS.le]
    have h3 : q * S * ‖others j y‖ / (K * q ^ 3) = S * (‖others j y‖ / K) / q ^ 2 := by
      field_simp
    rw [h3, Real.log_div (by positivity) (by positivity), Real.log_mul hS.ne' (by positivity),
      Real.log_pow]
    push_cast
    field_simp
  have h4 : Complex.exp (D * S * complexRadius (q * e * ‖others j y‖) ‖pos y j‖ -
      γ * (q * e) * (‖others j y‖ / ‖pos y j‖ : ℝ) * (Real.log S - 2 * Complex.log (q * e))) =
      Complex.exp (γ * (q * e) * (‖others j y‖ / ‖pos y j‖ : ℝ) *
        (Real.log (‖others j y‖ / K) + 2 * (e.arg * Complex.I))) *
      (Complex.exp (-(γ * e * fastLog j (K * q ^ 3) (rescale j (q * S) S y))) *
        Complex.exp (D * S * complexRadius (q * e * ‖others j y‖) ‖pos y j‖)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, h1, h2]
    congr 1
    push_cast
    ring
  rw [turnedWave_rescale D γ u _ hϑ hq hS hr, scaledWave, scaleWeight, h4]
  ring

/-- On the unit circle `1 - cos β ≤ β sin β`. -/
lemma one_sub_re_le_arg_mul (he : ‖e‖ = 1) (hϑ : 0 < e.re) : 1 - e.re ≤ e.arg * e.im := by
  have h0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have h1 : e.re = Real.cos e.arg := by rw [Complex.cos_arg h0, he, div_one]
  have h2 : e.im = Real.sin e.arg := by rw [Complex.sin_arg, he, div_one]
  have h3 : |e.arg| ≤ Real.pi / 2 := (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hϑ)).le
  rw [h1, h2]
  set β := e.arg
  have h4 : β * Real.sin β = |β| * Real.sin |β| := by
    rcases abs_choice β with h | h <;> rw [h]
    rw [Real.sin_neg]
    ring
  have h5 := Real.mul_le_sin (abs_nonneg β) h3
  have h6 := Real.one_sub_sq_div_two_le_cos (x := β)
  have h7 : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  rw [h4]
  calc 1 - Real.cos β ≤ |β| * (1 / 2 * |β|) := by
        have := sq_abs β
        nlinarith
    _ ≤ |β| * (2 / Real.pi * |β|) := by gcongr
    _ ≤ _ := by gcongr

/-- The factor between the two weights decays in `|κ|`. -/
lemma norm_scale_factor_le (hγ : 0 ≤ γ) {K t r : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q) (he : ‖e‖ = 1)
    (hϑ : 0 < e.re) (hr0 : 0 < r) (hr : r ≤ 3 / 2) (ht : t ∈ Icc (1 / 2 : ℝ) (6 / 5)) :
    ‖Complex.exp (γ * (q * e) * (t : ℝ) * (Real.log (r / K) + 2 * (e.arg * Complex.I)))‖ ≤
      Real.exp (-γ * q + 3 * γ * (e.re * q)) := by
  have h1 : (γ * (q * e) * (t : ℝ) * (Real.log (r / K) + 2 * (e.arg * Complex.I)) : ℂ).re =
      γ * q * t * (e.re * Real.log (r / K) - 2 * (e.arg * e.im)) := by
    have h2 : (γ * (q * e) * (t : ℝ) * (Real.log (r / K) + 2 * (e.arg * Complex.I)) : ℂ) =
        ((γ * q * t : ℝ) : ℂ) * (e * (Real.log (r / K) + 2 * (e.arg * Complex.I))) := by
      push_cast
      ring
    rw [h2, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [Complex.norm_exp, h1]
  refine Real.exp_le_exp.2 ?_
  have h3 := one_sub_re_le_arg_mul he hϑ
  have h4 : Real.log (r / K) ≤ 1 / 2 := by
    have h5 : r / K ≤ 3 / 2 := (div_le_self hr0.le hK).trans hr
    have := Real.log_le_sub_one_of_pos (show 0 < r / K by positivity)
    linarith
  have h6 : e.re * Real.log (r / K) - 2 * (e.arg * e.im) ≤ 5 / 2 * e.re - 2 := by nlinarith
  have h8 : 0 ≤ t := by linarith [ht.1]
  calc _ ≤ γ * q * t * (5 / 2 * e.re - 2) := by gcongr
    _ = γ * q * (5 / 2 * (t * e.re) - 2 * t) := by ring
    _ ≤ γ * q * (3 * e.re - 1) := by
        have h7 : t * e.re ≤ 6 / 5 * e.re := by gcongr; exact ht.2
        gcongr ?_ * ?_
        linarith [ht.1]
    _ = _ := by ring

section Holomorphic

variable {c : ℝ} {P : Set (Config n)}

lemma continuousOn_scaleWeight (hP : IsPatch j c P) (D γ S : ℝ) :
    ContinuousOn (fun p : ℂ × Config n => scaleWeight D γ j S p.1 p.2) ({κ | 0 < κ.re} ×ˢ P) := by
  have h2 : Continuous fun p : ℂ × Config n => ‖others j p.2‖ :=
    (continuous_others.comp continuous_snd).norm
  have h3 : Continuous fun p : ℂ × Config n => ‖pos p.2 j‖ :=
    ((continuous_pos j).comp continuous_snd).norm
  have h4 : ContinuousOn (fun p : ℂ × Config n => Complex.exp (-(γ * p.1 *
      (‖others j p.2‖ / ‖pos p.2 j‖ : ℝ) * (Real.log S - 2 * Complex.log p.1))))
      ({κ | 0 < κ.re} ×ˢ P) := by
    refine ContinuousOn.cexp (ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul (by fun_prop)
      (Complex.continuous_ofReal.comp_continuousOn (h2.continuousOn.div h3.continuousOn
        fun p hp => ?_))) (continuousOn_const.sub (continuousOn_const.mul
          (continuous_fst.continuousOn.clog fun p hp => .inl hp.1)))))
    have := hP.pos_ge p.2 hp.2
    linarith
  refine ((continuousOn_radius hP S D).mul h4).congr fun p hp => ?_
  rw [Pi.mul_apply, scaleWeight, sub_eq_add_neg, Complex.exp_add]

lemma differentiableAt_scaleWeight {κ : ℂ} (hκ : 0 < κ.re) (hr : 0 < ‖others j y‖) (D γ S : ℝ) :
    DifferentiableAt ℂ (fun κ => scaleWeight D γ j S κ y) κ := by
  have h1 : 0 < (κ * (‖others j y‖ : ℂ)).re := by
    rw [Complex.re_mul_ofReal]
    exact mul_pos hκ hr
  have h2 : DifferentiableAt ℂ (fun κ : ℂ => complexRadius (κ * ‖others j y‖) ‖pos y j‖) κ :=
    (differentiableAt_complexRadius ‖pos y j‖ h1).comp κ (f := fun κ : ℂ =>
      κ * (‖others j y‖ : ℂ)) (by fun_prop)
  have h3 : DifferentiableAt ℂ Complex.log κ := Complex.differentiableAt_log (.inl hκ)
  unfold scaleWeight
  fun_prop

end Holomorphic

section Bound

variable {mol : Molecule} {c C : ℝ} {Ψ : Config n → ℂ} {u : ℝ → Config n → ℂ}

lemma IsFastContinuation.aestronglyMeasurable_scaleWeight_mul {P : Set (Config n)} {κ : ℂ}
    (h : IsFastContinuation mol D j c C Ψ u) (hC : 1 ≤ C) (hD : 0 < D) (hP : IsPatch j c P)
    (hS : 2 * C ≤ S) (hκ : κ ∈ scaleSet C S) (γ : ℝ) :
    AEStronglyMeasurable (fun y => scaleWeight D γ j S κ y * atScale j u κ (S • y))
      (volume.restrict P) := by
  have h2 : MemLp (fun x => atScale j u κ (S • x)) 2 (volume.restrict P) :=
    (h.eLpNorm_atScale_le hD hP hC hS hκ).trans_lt ENNReal.ofReal_lt_top
  have hκ0 : 0 < κ.re := by linarith [hκ.1]
  exact (((continuousOn_scaleWeight hP D γ S).comp (f := fun x => (κ, x)) (by fun_prop)
    fun x hx => ⟨hκ0, hx⟩).aestronglyMeasurable hP.compact.measurableSet).mul
      h2.aestronglyMeasurable

/-- The distances on a patch of the inner cone. -/
lemma ratio_mem (hX : ‖pos X₀ j‖ = 1) (hρ : ρ ≤ 1 / 20) (hy : y ∈ conePatch j X₀ ρ) :
    0 < ‖pos y j‖ ∧ ‖others j y‖ / ‖pos y j‖ ∈ Icc (1 / 2 : ℝ) (6 / 5) := by
  obtain ⟨y1, y2, y3⟩ := conePatch_distances hy
  have hr : 0 < ‖others j y‖ := by linarith
  have h1 := abs_le.1 (abs_norm_pos_sub_one_le hX y3)
  rw [pos_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div] at h1
  have h2 : ‖pos y j‖ / ‖others j y‖ ∈ Icc (19 / 20 : ℝ) (21 / 20) :=
    ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h3 : 19 / 20 * ‖others j y‖ ≤ ‖pos y j‖ := (le_div_iff₀ hr).1 h2.1
  have h4 : ‖pos y j‖ ≤ 21 / 20 * ‖others j y‖ := (div_le_iff₀ hr).1 h2.2
  have h5 : 0 < ‖pos y j‖ := by linarith
  exact ⟨h5, (le_div_iff₀ h5).2 (by linarith), (div_le_iff₀ h5).2 (by linarith)⟩

/-- The bound in the part `|κ|^(1-ν) ≤ Re κ` of the half-plane. -/
theorem IsFastContinuation.exists_scaleWeight_bound (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : 0 ≤ mol.totalCharge) (hρ : 0 < ρ) (hX : ‖pos X₀ j‖ = 1)
    (hδ : 3 * ρ ≤ 1 / 20) (hP : IsPatch j c (conePatch j X₀ (3 * ρ)))
    (hP' : IsPatch j c (conePatch j X₀ ρ)) :
    ∃ ν ∈ Ioc (0 : ℝ) (1 / 50), ∃ A > 0, ∃ N : ℕ, ∃ K₀ ≥ 1, ∀ K ≥ K₀, ∃ B ≥ 0, ∃ q₂ ≥ 8,
      ∀ (κ : ℂ) (S : ℝ), q₂ ≤ ‖κ‖ → ‖κ‖ ^ (1 - ν) ≤ κ.re → 2 * K * ‖κ‖ ^ 2 ≤ S → 2 * C ≤ S →
        κ ∈ scaleSet C S ∧
        eLpNorm (fun y => scaleWeight D (mol.totalCharge / D) j S κ y * atScale j u κ (S • y)) 2
          (volume.restrict (conePatch j X₀ ρ)) ≤
        ENNReal.ofReal (S ^ N * Real.exp (-(mol.totalCharge / D) * ‖κ‖ +
          (B + A / K * Real.log S) * κ.re)) := by
  obtain ⟨ν, hν, A, hA, N, K₀, hK₀, h1⟩ := h.exists_turnedWave_bound hC hD hZ hρ hX hδ hP
  refine ⟨ν, hν, A, hA, N, K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨B, hB, q₂, hq₂, h2⟩ := h1 K hK
  set γ := mol.totalCharge / D with hγd
  have hγ : 0 ≤ γ := by positivity
  have hK1 : 1 ≤ K := hK₀.le.trans hK
  refine ⟨B + 3 * γ, by positivity, q₂, hq₂, fun κ S hq hκr hS hCS => ?_⟩
  set q := ‖κ‖ with hqd
  have hq0 : 0 < q := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  set e : ℂ := κ / q with hed
  have hqe : (q : ℂ) * e = κ := mul_div_cancel₀ _ (by exact_mod_cast hq0.ne')
  have he : ‖e‖ = 1 := by
    rw [hed, norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← hqd, div_self hq0.ne']
  have hre : e.re * q = κ.re := by
    rw [hed, Complex.div_ofReal_re, div_mul_cancel₀ _ hq0.ne']
  have hκ0 : 0 < κ.re := (Real.rpow_pos_of_pos hq0 _).trans_le hκr
  have hϑ : 0 < e.re := pos_of_mul_pos_left (hre ▸ hκ0) hq0.le
  have hϑq : q ^ (-ν) ≤ e.re := by
    refine le_of_mul_le_mul_right ?_ hq0
    calc q ^ (-ν) * q = q ^ (1 - ν) := by
          rw [← Real.rpow_add_one hq0.ne', neg_add_eq_sub]
      _ ≤ _ := by rwa [hre]
  obtain ⟨h3, h4⟩ := h2 e q S he hq hϑq hS
  rw [hqe] at h3
  refine ⟨h3, ?_⟩
  have hm := h.aestronglyMeasurable_scaleWeight_mul hC hD hP' hCS h3 γ
  have hlog : 0 ≤ Real.log S := Real.log_nonneg hS1
  set Y := S ^ N * Real.exp (-γ * q + (B + 3 * γ + A / K * Real.log S) * κ.re) with hY
  have hY0 : 0 ≤ Y := by positivity
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_two_sq hm, ← ENNReal.ofReal_pow hY0]
  have h5 : ∀ y ∈ conePatch j X₀ ρ, ‖scaleWeight D γ j S κ y * atScale j u κ (S • y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (-γ * q + 3 * γ * κ.re) ^ 2) *
        ‖turnedWave j D γ e u (K * q ^ 3) (rescale j (q * S) S y)‖ₑ ^ 2 := fun y hy => by
    obtain ⟨y1, y2, -⟩ := conePatch_distances hy
    obtain ⟨y3, y4⟩ := ratio_mem hX (by linarith) hy
    have h6 := scaleWeight_mul_atScale D γ u (by linarith : 0 < K) hq0 hS0 he hϑ
      (by linarith : 0 < ‖others j y‖) y3
    rw [hqe] at h6
    have h7 := norm_scale_factor_le hγ hK1 hq0.le he hϑ (by linarith : 0 < ‖others j y‖) y2 y4
    rw [hqe, hre] at h7
    rw [h6, eNorm_mul, mul_pow, ENNReal.ofReal_pow (Real.exp_pos _).le, ← ofReal_norm]
    gcongr
  refine (setLIntegral_mono' hP'.compact.measurableSet h5).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h4 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : 1 ≤ S ^ N * Real.exp ((B + A / K * Real.log S) * κ.re) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS1) (Real.one_le_exp (by positivity))
  rw [hre]
  calc _ ≤ Real.exp (-γ * q + 3 * γ * κ.re) ^ 2 *
        (S ^ N * Real.exp ((B + A / K * Real.log S) * κ.re)) ^ 2 := by
        gcongr
        exact le_self_pow₀ h8 two_ne_zero
    _ = Y ^ 2 := by
        rw [← mul_pow, hY, mul_left_comm, ← Real.exp_add]
        congr 3
        ring

/-- **The gain at real scales.** At the scale `x` in the other electrons the function is smaller
than its weight by a power of `S` whose exponent is proportional to `x`. -/
theorem IsFastContinuation.exists_real_bound (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : 0 < mol.totalCharge) (hρ : 0 < ρ) (hX : ‖pos X₀ j‖ = 1)
    (hδ : 3 * ρ ≤ 1 / 20) (hP : IsPatch j c (conePatch j X₀ (3 * ρ)))
    (hP' : IsPatch j c (conePatch j X₀ ρ)) :
    ∃ c₁ > 0, ∃ N : ℝ, ∃ X₁ ≥ 1, ∃ G : ℝ → ℝ, ∀ x : ℝ, x ≥ X₁ → ∃ S₀ : ℝ, ∀ S ≥ S₀,
      eLpNorm (fun y => scaleWeight D (mol.totalCharge / D) j S x y * atScale j u x (S • y)) 2
          (volume.restrict (conePatch j X₀ ρ)) ≤
        ENNReal.ofReal (Real.exp (G x + (N - c₁ * x) * Real.log S)) := by
  obtain ⟨ν, hν, A, hA, N, K₀, hK₀, h1⟩ := h.exists_scaleWeight_bound hC hD hZ.le hρ hX hδ hP hP'
  have hπ := Real.pi_pos
  set γ := mol.totalCharge / D with hγd
  have hγ : 0 < γ := by positivity
  set K := max K₀ (16 * Real.pi * A / γ) with hK
  have hK1 : 1 ≤ K := hK₀.le.trans (le_max_left _ _)
  have hK0 : 0 < K := by linarith
  have hK2 : A / K ≤ γ / (16 * Real.pi) := by
    have h2 : 16 * Real.pi * A / γ ≤ K := le_max_right _ _
    rw [div_le_iff₀ hγ] at h2
    rw [div_le_div_iff₀ hK0 (by positivity)]
    linarith
  obtain ⟨B, hB, q₂, hq₂, h2⟩ := h1 K (le_max_left _ _)
  obtain ⟨X, hX1, F, hF⟩ := exists_norm_le_of_curved (b := 1 - ν) (c := γ) (W := q₂)
    (by linarith [hν.2]) (by linarith [hν.1]) hγ
  refine ⟨γ / (16 * Real.pi), by positivity, N, max X q₂, hX1.le.trans (le_max_left _ _),
    fun x => B * x + γ / (8 * Real.pi) * x * Real.log (2 * K) + F x, fun x hx => ?_⟩
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hxq : q₂ ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := hX1.le.trans hxX
  have hx0 : 0 < x := by linarith
  refine ⟨max (2 * C) (max (2 * K * x ^ 2) (2 * K * F x ^ 2)), fun S hS => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hS
  obtain ⟨hS1, hS2, hS3⟩ := hS
  have hS0 : 0 < S := by linarith
  set L := √(S / (2 * K)) with hL
  have hLF : F x ≤ L := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hLsq : L ^ 2 = S / (2 * K) := Real.sq_sqrt (by positivity)
  have hL0 : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hlogL : 2 * Real.log L = Real.log S - Real.log (2 * K) := by
    rw [← Real.log_div hS0.ne' (by positivity), ← hLsq, Real.log_pow]
    push_cast
    ring
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h3 := (h2 x S (by rwa [hnx]) (by
    rw [hnx, Complex.ofReal_re]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hν.1])).trans_eq (Real.rpow_one x))
    (by rwa [hnx]) hS1).2
  refine eLpNorm_le_of_average_le hP'.compact.measurableSet (h3.trans_lt ENNReal.ofReal_lt_top)
    fun b hb hbP hb1 => ?_
  have h4 : ∀ κ : ℂ, q₂ < ‖κ‖ → ‖κ‖ < L → ‖κ‖ ^ (1 - ν) < κ.re → κ ∈ scaleSet C S ∧
      eLpNorm (fun y => scaleWeight D γ j S κ y * atScale j u κ (S • y)) 2
        (volume.restrict (conePatch j X₀ ρ)) ≤ ENNReal.ofReal (S ^ N * Real.exp (-γ * ‖κ‖ +
          (B + A / K * Real.log S) * κ.re)) := fun κ k1 k2 k3 => by
    refine h2 κ S k1.le k3.le ?_ hS1
    have h5 : ‖κ‖ ^ 2 ≤ L ^ 2 := by gcongr
    rw [hLsq, le_div_iff₀ (by positivity)] at h5
    linarith
  have h5 := hF x hxX L hLF (S ^ N) (by positivity) (B + A / K * Real.log S)
    (fun κ => ∫ y, b y * (scaleWeight D γ j S κ y * atScale j u κ (S • y)))
    ((h.differentiableOn_scaledWave hD hP' hC hS1 ((continuousOn_scaleWeight hP' D γ S).mono
      (prod_mono (fun κ hκ => (by linarith [hκ.1] : 0 < κ.re)) subset_rfl)) (fun y hy κ hκ =>
        (differentiableAt_scaleWeight (by linarith [hκ.1]) (by linarith [hP'.others_ge y hy])
          D γ S).differentiableWithinAt) hb hbP).mono fun κ hκ => (h4 κ hκ.1 hκ.2.1 hκ.2.2).1)
    fun κ k1 k2 k3 => norm_average_le (by positivity) (h4 κ k1 k2 k3).2 hb hbP hb1
  refine h5.trans ?_
  rw [← Real.exp_log (pow_pos hS0 N), Real.log_pow, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h6 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h7 : A / K * (x * Real.log S) ≤ γ / (16 * Real.pi) * (x * Real.log S) := by gcongr
  have h8 : γ / (4 * Real.pi) * x * Real.log L =
      2 * (γ / (16 * Real.pi) * (x * Real.log S)) -
        γ / (8 * Real.pi) * x * Real.log (2 * K) := by
    rw [show Real.log L = (Real.log S - Real.log (2 * K)) / 2 by linarith]
    field_simp
    ring
  rw [h8]
  linarith

end Bound

end MolecularGround
