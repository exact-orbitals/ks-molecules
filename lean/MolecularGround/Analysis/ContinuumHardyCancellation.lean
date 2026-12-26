module

public import MolecularGround.Analysis.GradientBound

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

/-- Exact limit of the regularized integration identity at the physical
origin. Unlike Hardy's inequality, this is equality for every weak H¹
field, and is precisely the radial kinetic total derivative cancellation. -/
theorem continuumHardyCancellation {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {u : R3→F} {g : Fin 3→R3→F} (h : HasH1Gradient u g) :
    (∫ x, (‖x‖^2)⁻¹*‖u x‖^2) =
      ∫ x, ∑ i : Fin 3, -(2*(x i*(‖x‖^2)⁻¹*inner ℝ (g i x) (u x))) := by
  let ε : ℕ→ℝ := fun n => 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let s : ℕ→R3→ℝ := fun n x => (‖x‖^2+ε n)⁻¹
  let A : ℕ→R3→ℝ := fun n x => (3*s n x-2*‖x‖^2*(s n x)^2)*‖u x‖^2
  let B : ℕ→R3→ℝ := fun n x => ∑ i : Fin 3, -(2*(x i*s n x*inner ℝ (g i x) (u x)))
  have hAB (n : ℕ) : (∫ x,A n x)=∫ x,B n x := by
    have hh := (h.hardyField_identity isRelative_id (0:R3) (hε n)).2.2.2
    simpa [A,B,s,ContinuousLinearMap.id_apply,id] using hh
  have hH : MemLp (fun x => ‖x‖⁻¹ • u x) 2 volume := by
    simpa [ContinuousLinearMap.id_apply,id] using (h.hardy isRelative_id (0:R3)).1
  have hHsq : Integrable (fun x => ‖‖x‖⁻¹ • u x‖^2) := hH.integrable_norm_pow two_ne_zero
  have hdomA : Integrable (fun x => 3*‖‖x‖⁻¹ • u x‖^2) := hHsq.const_mul 3
  have hdomB : Integrable (fun x => ∑ i : Fin 3, 2*(‖g i x‖*‖‖x‖⁻¹ • u x‖)) := by
    apply integrable_finsetSum
    intro i hi
    have hI := integrable_inner_of_memLp (h.memLp_gradient i).norm hH.norm
    exact (by simpa [Real.inner_apply,mul_comm] using hI : Integrable (fun x => ‖g i x‖*‖‖x‖⁻¹ • u x‖)).const_mul 2
  have hs0 (n : ℕ) (x : R3) : 0<s n x := by dsimp [s]; positivity
  have hsle (n : ℕ) {x : R3} (hx : x≠0) : s n x≤(‖x‖^2)⁻¹ := by
    exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.2 hx)) (by have := hε n; linarith)
  have hsBound (n : ℕ) (x : R3) : ‖x‖^2*(s n x)^2≤ s n x := by
    have hh : (‖x‖^2+ε n)*s n x=1 := mul_inv_cancel₀ (by positivity)
    have h1 := mul_nonneg (hε n).le (sq_nonneg (s n x))
    have h2 := mul_le_mul_of_nonneg_right (le_of_eq hh) (hs0 n x).le
    nlinarith only [h1,h2]
  have hAe : ∀ᵐ x : R3, x≠0 := by
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    simpa using hx
  have hAm (n : ℕ) : AEStronglyMeasurable (A n) volume := by
    dsimp [A,s]
    have hn : Continuous (fun x : R3 => ‖x‖^2+ε n) := (continuous_norm.pow 2).add continuous_const
    have hh : ∀ x : R3, ‖x‖^2+ε n≠0 := by intro x; positivity
    exact (((continuous_const.mul (hn.inv₀ hh)).sub
      ((continuous_const.mul (continuous_norm.pow 2)).mul ((hn.inv₀ hh).pow 2))).aestronglyMeasurable.mul
      (h.memLp.aestronglyMeasurable.norm.pow 2))
  have hBm (n : ℕ) : AEStronglyMeasurable (B n) volume := by
    dsimp [B,s]
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    have hn : Continuous (fun x : R3 => ‖x‖^2+ε n) := (continuous_norm.pow 2).add continuous_const
    have hh : ∀ x : R3, ‖x‖^2+ε n≠0 := by intro x; positivity
    have hc := (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.mul (hn.inv₀ hh)
    exact (aestronglyMeasurable_const.mul (hc.aestronglyMeasurable.mul
      ((h.memLp_gradient i).aestronglyMeasurable.inner h.memLp.aestronglyMeasurable))).neg
  have hAb : ∀ n, ∀ᵐ x ∂volume, ‖A n x‖ ≤ 3*‖‖x‖⁻¹ • u x‖^2 := by
    intro n
    filter_upwards [hAe] with x hx
    have h0 : 0≤3*s n x-2*‖x‖^2*(s n x)^2 := by linarith [hsBound n x,hs0 n x]
    have h1 : 3*s n x-2*‖x‖^2*(s n x)^2≤3*(‖x‖^2)⁻¹ := by
      linarith [hsle n hx, mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg (s n x))]
    dsimp [A]
    rw [abs_of_nonneg (mul_nonneg h0 (sq_nonneg _)),norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),mul_pow,inv_pow]
    have hh := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u x‖)
    simpa only [mul_assoc,s,inv_pow] using hh
  have hBb : ∀ n, ∀ᵐ x ∂volume, ‖B n x‖ ≤ ∑ i : Fin 3, 2*(‖g i x‖*‖‖x‖⁻¹ • u x‖) := by
    intro n
    filter_upwards [hAe] with x hx
    unfold B
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    have hr : 0<‖x‖ := norm_pos_iff.2 hx
    have hxi : |x i|≤‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hfield : |x i| *s n x≤‖x‖⁻¹ := by
      have hh := mul_le_mul hxi (hsle n hx) (hs0 n x).le (norm_nonneg x)
      exact hh.trans_eq (by field_simp)
    rw [norm_neg,norm_mul,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hs0 n x).le,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    norm_num
    have h1 := mul_le_mul hfield (abs_real_inner_le_norm (g i x) (u x))
      (abs_nonneg _) (inv_nonneg.2 hr.le)
    nlinarith
  have hslim {x : R3} (hx : x≠0) : Tendsto (fun n => s n x) atTop (𝓝 ((‖x‖^2)⁻¹)) := by
    simpa [s] using ((hεt.const_add (‖x‖^2)).inv₀ (by simp [norm_ne_zero_iff.2 hx]))
  have hAlim : ∀ᵐ x ∂volume, Tendsto (fun n => A n x) atTop (𝓝 ((‖x‖^2)⁻¹*‖u x‖^2)) := by
    filter_upwards [hAe] with x hx
    have hh := (((hslim hx).const_mul 3).sub (((hslim hx).pow 2).const_mul (2*‖x‖^2))).mul_const (‖u x‖^2)
    have he : (3*(‖x‖^2)⁻¹-2*‖x‖^2*((‖x‖^2)⁻¹)^2)*‖u x‖^2 =
        (‖x‖^2)⁻¹*‖u x‖^2 := by field_simp [norm_ne_zero_iff.2 hx]; ring
    rw [he] at hh
    exact hh
  have hBlim : ∀ᵐ x ∂volume, Tendsto (fun n => B n x) atTop
      (𝓝 (∑ i : Fin 3, -(2*(x i*(‖x‖^2)⁻¹*inner ℝ (g i x) (u x))))) := by
    filter_upwards [hAe] with x hx
    apply tendsto_finsetSum
    intro i hi
    exact ((((hslim hx).const_mul (x i)).mul_const (inner ℝ (g i x) (u x))).const_mul 2).neg
  have h1 := tendsto_integral_of_dominated_convergence _ hAm hdomA hAb hAlim
  have h2 := tendsto_integral_of_dominated_convergence _ hBm hdomB hBb hBlim
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall (fun n => (hAB n).symm)))

end MolecularGround
