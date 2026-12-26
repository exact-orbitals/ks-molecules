module

public import MolecularGround.Analysis.WeightedEnergy

/-!
# The gradient under a cutoff

Let `w` be in `H²`. If a smooth function `a` and its first derivatives are at most `s`, then the
norm of `a ∇w` is bounded by the norms of `s w` and of `a (H_n - E) w`
(`exists_eLpNorm_smul_gradient_le`). For a solution of `H_n w = E w` the second norm is zero.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {E : ℝ} {w : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}

lemma eLpNorm_le_ofReal_sqrt {f : Config n → ℂ} (hf : MemLp f 2 volume) {B : ℝ}
    (hB : ∫ x, ‖f x‖ ^ 2 ≤ B) : eLpNorm f 2 volume ≤ ENNReal.ofReal √B := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rwa [toReal_eLpNorm_sq hf]

/-- **The gradient under a cutoff.** -/
theorem exists_eLpNorm_smul_gradient_le (mol : Molecule) (n : ℕ) (E : ℝ) : ∃ C : ℝ≥0,
    ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
    ∀ a s : Config n → ℝ, ContDiff ℝ ∞ a → (∀ x, |a x| ≤ s x) →
      (∀ i x, |partialDeriv i a x| ≤ s x) → ∀ i,
      eLpNorm (fun x => a x • g i x) 2 volume ≤ C * (eLpNorm (fun x => s x • w x) 2 volume +
        eLpNorm (fun x => a x • mol.shifted E w l x) 2 volume) := by
  obtain ⟨C₀, hC₀, hen⟩ := exists_energy_bound mol n E
  obtain ⟨χ, C₁, hC₁, hχ, hχ1, hχt, hχd, -⟩ := exists_cutoff (Fin n × Fin 3)
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  set C₂ : ℝ := (2 * N + C₀) * (1 + C₁) ^ 2 + 1 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨Real.toNNReal (√C₂ + 1), fun w l g h a s ha h0 h1 i => ?_⟩
  by_cases hs : MemLp (fun x => s x • w x) 2 volume
  swap
  · have h2 : eLpNorm (fun x => s x • w x) 2 volume = ⊤ := by
      by_contra h3
      exact hs (lt_top_iff_ne_top.2 h3)
    rw [h2, top_add, ENNReal.mul_top]
    · exact le_top
    · rw [Ne, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero]
      have := Real.sqrt_nonneg C₂
      linarith
  by_cases hf : MemLp (fun x => a x • mol.shifted E w l x) 2 volume
  swap
  · have h2 : eLpNorm (fun x => a x • mol.shifted E w l x) 2 volume = ⊤ := by
      by_contra h3
      exact hf (lt_top_iff_ne_top.2 h3)
    rw [h2, add_top, ENNReal.mul_top]
    · exact le_top
    · rw [Ne, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero]
      have := Real.sqrt_nonneg C₂
      linarith
  have hH := h.hasH1Gradient
  have hs0 : ∀ x, 0 ≤ s x := fun x => (abs_nonneg _).trans (h0 x)
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  set I := ∫ x, ‖s x • w x‖ ^ 2 with hI
  set J := ∫ x, ‖a x • mol.shifted E w l x‖ ^ 2 with hJ
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  let ζ : ℕ → Config n → ℝ := fun k x => χ k x * a x
  have hζ : ∀ k, IsTest (ζ k) := fun k => ⟨(hχ k).smooth.mul ha, (hχ k).compact.mul_right⟩
  have hζd : ∀ k i x, partialDeriv i (ζ k) x =
      χ k x * partialDeriv i a x + partialDeriv i (χ k) x * a x := fun k i x =>
    partialDeriv_mul ((hχ k).smooth.differentiable (by simp) x) (ha.differentiable (by simp) x) i
  have hC₁k : ∀ k : ℕ, C₁ / (k + 1) ≤ C₁ := fun k =>
    div_le_self hC₁ (by linarith [k.cast_nonneg (α := ℝ)])
  have b0 : ∀ k x, |ζ k x| ≤ (1 + C₁) * s x := fun k x => by
    have h2 : |χ k x| * |a x| ≤ 1 * s x :=
      mul_le_mul (hχ1 k x) (h0 x) (abs_nonneg _) zero_le_one
    have := mul_nonneg hC₁ (hs0 x)
    rw [abs_mul]
    linarith
  have b1 : ∀ k i x, |partialDeriv i (ζ k) x| ≤ (1 + C₁) * s x := fun k i x => by
    have h2 : |χ k x| * |partialDeriv i a x| ≤ 1 * s x :=
      mul_le_mul (hχ1 k x) (h1 i x) (abs_nonneg _) zero_le_one
    have h3 : |partialDeriv i (χ k) x| * |a x| ≤ C₁ * s x :=
      mul_le_mul ((hχd k i x).trans (hC₁k k)) (h0 x) (abs_nonneg _) hC₁
    rw [hζd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith
  have key : ∀ b : Config n → ℝ, IsTest b → (∀ x, |b x| ≤ (1 + C₁) * s x) →
      ∫ x, ‖b x • w x‖ ^ 2 ≤ (1 + C₁) ^ 2 * I := by
    intro b hb hbs
    rw [hI, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ((sq hs).const_mul _)
      (ae_of_all _ fun x => ?_)
    simp only [norm_smul, Real.norm_eq_abs, mul_pow _ ‖w x‖, abs_of_nonneg (hs0 x)]
    rw [← mul_assoc, ← mul_pow (1 + C₁)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbs x) 2) (sq_nonneg _)
  have key' : ∀ k, ∫ x, ‖ζ k x • mol.shifted E w l x‖ ^ 2 ≤ J := by
    intro k
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (sq hf)
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    simp only [ζ, mul_smul]
    rw [norm_smul (χ k x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k x)
  let v : ℕ → Config n → ℂ := fun k x => ζ k x • g i x + partialDeriv i (ζ k) x • w x
  have hv : ∀ k, MemLp (v k) 2 volume := fun k =>
    (memLp_smul_of_compact (hζ k).smooth.continuous (hζ k).compact (hH.memLp_gradient i)).add
      (memLp_smul_of_compact ((hζ k).partialDeriv i).smooth.continuous
        ((hζ k).partialDeriv i).compact hH.memLp)
  have hb : ∀ k, ∫ x, ‖v k x‖ ^ 2 ≤ C₂ * (I + J) := by
    intro k
    refine (Finset.single_le_sum (f := fun i => ∫ x, ‖ζ k x • g i x +
      partialDeriv i (ζ k) x • w x‖ ^ 2) (fun i _ => integral_nonneg fun x => sq_nonneg _)
        (Finset.mem_univ i)).trans ((hen w l g h (ζ k) (hζ k)).trans ?_)
    have h2 : ∑ i, ∫ x, partialDeriv i (ζ k) x ^ 2 * ‖w x‖ ^ 2 ≤ N * ((1 + C₁) ^ 2 * I) := by
      refine (Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_)
        (key _ ((hζ k).partialDeriv i) (b1 k i))).trans (le_of_eq ?_)
      · simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have h3 := mul_le_mul_of_nonneg_left (key _ (hζ k) (b0 k)) hC₀
    have h4 : 0 ≤ (2 * N + C₀) * (1 + C₁) ^ 2 * J := by positivity
    have h5 : C₂ * (I + J) = 2 * (N * ((1 + C₁) ^ 2 * I)) + C₀ * ((1 + C₁) ^ 2 * I) + J +
        (I + (2 * N + C₀) * (1 + C₁) ^ 2 * J) := by
      rw [hC₂]
      ring
    linarith [key' k]
  have hlim : ∀ x, Tendsto (fun k => v k x) atTop
      (𝓝 (a x • g i x + partialDeriv i a x • w x)) := by
    intro x
    have h2 : Tendsto (fun k => χ k x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((hχt x).mono fun k hk => hk.symm)
    have h3 : Tendsto (fun k => partialDeriv i (χ k) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => hχd k i x) ?_
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C₁
    have h4 : Tendsto (fun k => (χ k x * a x) • g i x +
        (χ k x * partialDeriv i a x + partialDeriv i (χ k) x * a x) • w x) atTop
        (𝓝 ((1 * a x) • g i x + (1 * partialDeriv i a x + 0 * a x) • w x)) :=
      ((h2.mul_const _).smul_const _).add
        (((h2.mul_const _).add (h3.mul_const _)).smul_const _)
    simp only [one_mul, zero_mul, add_zero] at h4
    refine h4.congr fun k => ?_
    simp only [v, ζ]
    rw [← hζd]
  have h5 := memLp_of_tendsto hv (ae_of_all _ hlim) hb
  have h6 : ∀ x, ‖partialDeriv i a x • w x‖ ≤ ‖s x • w x‖ := fun x => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hs0 x)]
    exact mul_le_mul_of_nonneg_right (h1 i x) (norm_nonneg _)
  have h6' : MemLp (fun x => partialDeriv i a x • w x) 2 volume :=
    hs.of_le ((contDiff_partialDeriv ha i).continuous.aestronglyMeasurable.smul
      hH.memLp.aestronglyMeasurable) (ae_of_all _ h6)
  have h7 : eLpNorm (fun x => a x • g i x) 2 volume ≤
      eLpNorm (fun x => a x • g i x + partialDeriv i a x • w x) 2 volume +
        eLpNorm (fun x => partialDeriv i a x • w x) 2 volume := by
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_le (by norm_num))
    congr 1
    funext x
    simp
  have h8 : ENNReal.ofReal √(C₂ * (I + J)) ≤ ENNReal.ofReal √C₂ *
      (eLpNorm (fun x => s x • w x) 2 volume +
        eLpNorm (fun x => a x • mol.shifted E w l x) 2 volume) := by
    rw [← ENNReal.ofReal_toReal hs.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul hC₂0.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hI, hJ, ← toReal_eLpNorm_sq hs, ← toReal_eLpNorm_sq hf]
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm (fun x => s x • w x) 2 volume))
      (ENNReal.toReal_nonneg (a := eLpNorm (fun x => a x • mol.shifted E w l x) 2 volume))]
  have h9 : eLpNorm (fun x => partialDeriv i a x • w x) 2 volume ≤
      1 * (eLpNorm (fun x => s x • w x) 2 volume +
        eLpNorm (fun x => a x • mol.shifted E w l x) 2 volume) := by
    rw [one_mul]
    exact (eLpNorm_mono h6'.aestronglyMeasurable h6).trans le_self_add
  refine h7.trans ((add_le_add ((eLpNorm_le_ofReal_sqrt h5.1 h5.2).trans h8) h9).trans
    (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) zero_le_one]
  rfl

end MolecularGround
