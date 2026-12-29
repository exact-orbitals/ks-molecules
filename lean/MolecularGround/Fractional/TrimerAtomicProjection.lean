module

public import MolecularGround.Fractional.TrimerAtomicGap
public import MolecularGround.Fractional.TrimerLowSectorUpper

/-! Replacing the compact moment probe by a normalized near-ground trial. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Hydrogen

variable (z : R3) {b f : R3 → ℝ} {ε : ℝ}

private def q (f : R3 → ℝ) :=
  potentialForm (atomicPotential z) f + 1/2 * ∫ x, ‖f x‖ ^ 2

private lemma q_sub (hf : IsTest f) (hb : IsTest b) :
    q z (f - b) ≤ 2 * q z f + 2 * q z b := by
  let d := localDensity (atomicPotential z) (1/2)
  have ha : IsTest (f+b) := ⟨hf.smooth.add hb.smooth,hf.compact.add hb.compact⟩
  have hint {g} (hg : IsTest g) : Integrable (d g) :=
    density_integrable (atomic_locallyIntegrable z) hg _
  have he (x : R3) : d (f-b) x + d (f+b) x = 2*d f x + 2*d b x := by
    have hd i : partialDeriv i (f+b) x = partialDeriv i f x + partialDeriv i b x :=
      partialDeriv_add (hf.smooth.differentiable (by simp) x)
        (hb.smooth.differentiable (by simp) x) i
    have h i : (partialDeriv i f x - partialDeriv i b x)^2 +
        (partialDeriv i f x + partialDeriv i b x)^2 =
          2*(partialDeriv i f x)^2 + 2*(partialDeriv i b x)^2 := by ring
    have h' := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h'
    simp only [d,localDensity,partialDeriv_sub hf hb,hd,Pi.sub_apply,Pi.add_apply]
    linarith
  have h := integral_congr_ae (ae_of_all volume he)
  rw [integral_add (hint (isTest_sub hf hb)) (hint ha),integral_add ((hint hf).const_mul _)
    ((hint hb).const_mul _),integral_const_mul,integral_const_mul] at h
  have h1 {g} (hg : IsTest g) : (∫ x, d g x) = q z g :=
    density_integral (atomic_locallyIntegrable z) hg _
  rw [← h1 (isTest_sub hf hb), ← h1 hf, ← h1 hb, ← h]
  exact le_add_of_nonneg_right (atomic_lower z _ ha)

private lemma mass_diff (hf : IsTest f) (hb : IsTest b) (hn : (∫ x, b x ^ 2) = 1) (a : ℝ) :
    (∫ x, ‖f x - a * b x‖ ^ 2) =
      (∫ x, ‖f x‖^2) - 2*a*(∫ x, b x*f x) + a^2 := by
  have hi : Integrable (fun x => b x^2) := by
    simpa [Real.norm_eq_abs] using hb.memLp.integrable_norm_pow two_ne_zero
  have hh : Integrable (fun x => b x*f x) := hb.memLp.integrable_mul hf.memLp
  conv_rhs => rhs; rw [← mul_one (a^2),← hn]
  rw [← integral_const_mul,← integral_const_mul (a^2)]
  erw [← integral_sub (hf.memLp.integrable_norm_pow two_ne_zero) (hh.const_mul _),
    ← integral_add ((hf.memLp.integrable_norm_pow two_ne_zero).sub
      (hh.const_mul _)) (hi.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  ring

private lemma q_orth (hf : IsTest f) (ho : (∫ x, probe z x * f x) = 0) :
    atomicGap * (∫ x, ‖f x‖ ^ 2) ≤ q z f := by
  unfold q
  linarith [atomic_orthogonal_gap z hf ho]

/-- Control the L² distance to a normalized near-ground line by the energy excess. -/
theorem near_ground_gap (hf : IsTest f) (hb : IsTest b) (hn : (∫ x, b x ^ 2) = 1)
    (ht : potentialForm (atomicPotential z) b ≤ -1/2 + ε) (he : 0 ≤ ε)
    (he' : 8*ε ≤ atomicGap) :
    atomicGap / 4 * ((∫ x, ‖f x‖^2) - (∫ x, b x*f x)^2) ≤
      potentialForm (atomicPotential z) f + (1/2 + 2*ε) * (∫ x, ‖f x‖^2) := by
  have h1 : (∫ x, ‖b x‖ ^ 2) = 1 := by simpa [Real.norm_eq_abs] using hn
  have hq : q z b ≤ ε := by unfold q; rw [h1]; linarith
  have hp : (∫ x, probe z x * b x) ≠ 0 := by
    intro h
    have h' := q_orth z hb h
    rw [h1] at h'
    linarith [atomicGap_pos]
  let a := (∫ x, probe z x * f x) / (∫ x, probe z x * b x)
  let w (x : R3) := a * b x
  have hw : IsTest w := ⟨contDiff_const.mul hb.smooth,hb.compact.mul_left⟩
  have ho : (∫ x, probe z x * (f - w) x) = 0 := by
    simp only [Pi.sub_apply,w,mul_sub,mul_left_comm (probe z _) a]
    have h2 : Integrable (fun x => probe z x * f x) := (probe_mem z).integrable_mul hf.memLp
    have h3 : Integrable (fun x => probe z x * b x) := (probe_mem z).integrable_mul hb.memLp
    rw [integral_sub h2 (h3.const_mul _),integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm
  have hw' : q z w ≤ a^2 * ε := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq (sq_nonneg a))
    unfold q w
    rw [form_const hb]
    simp only [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs,integral_const_mul]
    ring
  let m := ∫ x, ‖f x‖^2
  let c := ∫ x, b x*f x
  let d := ∫ x, ‖(f-w) x‖^2
  have hc : c^2 ≤ m := by
    have h2 := integral_nonneg (μ := volume) (fun x => sq_nonneg ‖f x - c*b x‖)
    rw [mass_diff hf hb hn] at h2
    unfold m c at *
    linarith
  have hd : d = m - 2*a*c + a^2 := mass_diff hf hb hn a
  have h₀ : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have h₁ : m - c^2 ≤ d := by linarith [sq_nonneg (a-c)]
  have h₂ : a^2 ≤ 2*d + 2*m := by linarith [sq_nonneg (a-2*c)]
  have h₃ : atomicGap*d ≤ 2*q z f + 2*(a^2 * ε) :=
    (q_orth z (isTest_sub hf hw) ho).trans ((q_sub z hf hw).trans
      (by linarith))
  have h₄ : atomicGap/4 * (m-c^2) ≤ q z f + 2*ε*m := by
    linarith [mul_le_mul_of_nonneg_right h₂ he, mul_le_mul_of_nonneg_right he' h₀,
      mul_le_mul_of_nonneg_left h₁ atomicGap_pos.le]
  unfold q m c at h₄
  linarith

theorem near_ground_gap_complex {u : R3 → ℂ} (hu : IsTest u) (hb : IsTest b)
    (hn : (∫ x, b x ^ 2) = 1) (ht : potentialForm (atomicPotential z) b ≤ -1/2 + ε)
    (he : 0 ≤ ε) (he' : 8*ε ≤ atomicGap) :
    atomicGap / 4 * ((∫ x, ‖u x‖^2) - ‖∫ x, ⟪(b x : ℂ),u x⟫_ℂ‖^2) ≤
      potentialForm (atomicPotential z) u + (1/2 + 2*ε) * (∫ x, ‖u x‖^2) := by
  have hr : IsTest (fun x => (u x).re) := hu.clm Complex.reCLM
  have hi : IsTest (fun x => (u x).im) := hu.clm Complex.imCLM
  have hm : (∫ x, ‖u x‖ ^ 2) = (∫ x, ‖(u x).re‖ ^ 2) + ∫ x, ‖(u x).im‖ ^ 2 := by
    rw [← integral_add (hr.memLp.integrable_norm_pow two_ne_zero)
      (hi.memLp.integrable_norm_pow two_ne_zero)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [norm_sq_eq_re_im, Real.norm_eq_abs])
  have hp := L2Limit.integrable_smul hb.memLp hu.memLp
  have hrp := integral_re hp
  have hip := integral_im hp
  simp only [RCLike.re_to_complex,RCLike.im_to_complex,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hrp hip
  have h (x : R3) : ⟪(b x : ℂ),u x⟫_ℂ = b x • u x := by
    simp [RCLike.inner_apply,Complex.real_smul,mul_comm]
  simp_rw [h]
  rw [potentialForm_re_im _ (atomic_locallyIntegrable z) hu,hm,norm_sq_eq_re_im,← hrp,← hip]
  linarith [near_ground_gap z hr hb hn ht he he',near_ground_gap z hi hb hn ht he he']

end MolecularGround.Fractional.Trimer.Hydrogen
