module

public import MolecularGround.Proofs.HalfPlane

/-!
# Half strip

A bounded holomorphic function on the half strip `Re z < x₀`, `|Im z| < θ` that is at most
`M exp (-c exp (-Re z))` on both edges is zero, if `θ ≥ π / 2`. The map
`w ↦ a - (2 θ / π) log w` takes the part `|w| > 1` of the right half-plane to the half strip
`Re z < a`, `|Im z| < θ`, and the imaginary axis to the edges. As `2 θ / π ≥ 1`, the bound on the
edges becomes exponential decay in `|w|`, and `halfPlaneLemma` applies.
-/

open Complex Set

public section

namespace MolecularGround

/-- **Half strip.** A bounded holomorphic function on a half strip with half width `θ ≥ π / 2`, in
which `exp (-z)` is large, is zero if it decays exponentially in `|exp (-z)|` on both edges. -/
theorem eq_zero_of_decay_on_edges {d : ℂ → ℂ} {θ x₀ M c : ℝ} (hθ : Real.pi / 2 ≤ θ) (hc : 0 < c)
    (hd : DifferentiableOn ℂ d {z | z.re < x₀ ∧ |z.im| < θ})
    (hcont : ContinuousOn d {z | z.re < x₀ ∧ |z.im| ≤ θ})
    (hM : ∀ z : ℂ, z.re < x₀ → |z.im| ≤ θ → ‖d z‖ ≤ M)
    (hedge : ∀ z : ℂ, z.re < x₀ → |z.im| = θ → ‖d z‖ ≤ M * Real.exp (-c * Real.exp (-z.re)))
    {z : ℂ} (hz : z.re < x₀) (hz' : |z.im| < θ) : d z = 0 := by
  have hπ := Real.pi_pos
  -- the half strip ends at `a`, between `z` and `x₀`
  obtain ⟨a, hza, hax⟩ := exists_between hz
  set s : ℝ := 2 * θ / Real.pi with hs
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ hπ]
    linarith
  have hsθ : s * (Real.pi / 2) = θ := by
    rw [hs]
    field_simp
  let g : ℂ → ℂ := fun w => a - s * log w
  have hre (w : ℂ) : (g w).re = a - s * Real.log ‖w‖ := by simp [g, log_re]
  have him (w : ℂ) : (g w).im = -(s * arg w) := by simp [g, log_im]
  have habs (w : ℂ) : |(g w).im| = s * |arg w| := by
    rw [him, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
  have hre_lt {w : ℂ} (hw : 1 ≤ ‖w‖) : (g w).re < x₀ := by
    rw [hre]
    nlinarith [Real.log_nonneg hw]
  have him_le {w : ℂ} (hw : 0 ≤ w.re) : |(g w).im| ≤ θ := by
    rw [habs, ← hsθ]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi_div_two_iff.2 hw) (by linarith)
  have hslit {w : ℂ} (hw : 0 ≤ w.re) (hw' : 1 ≤ ‖w‖) : w ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.2 ⟨fun h => ?_, fun h => ?_⟩
    · have := (le_abs_self _).trans (abs_arg_le_pi_div_two_iff.2 hw)
      linarith
    · rw [h, norm_zero] at hw'
      linarith
  have hgd {w : ℂ} (hw : w ∈ slitPlane) : DifferentiableAt ℂ g w := by
    fun_prop (disch := exact hw)
  have h2 : (((a : ℂ) - z) / s).im = -(z.im / s) := by
    rw [div_ofReal_im, sub_im, ofReal_im, zero_sub, neg_div]
  have h3 : |z.im / s| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < s), div_lt_iff₀ (by linarith), mul_comm, hsθ]
    exact hz'
  have h1 := halfPlaneLemma (fun w => d (g w)) M (c * Real.exp (-a)) (by positivity) ?_ ?_
    (fun w hw hw' => hM _ (hre_lt hw') (him_le hw)) ?_ (exp ((a - z) / s)) ?_ ?_
  · -- the point `z`
    have h4 : g (exp ((a - z) / s)) = z := by
      have h5 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
      simp only [g]
      rw [log_exp (by rw [h2]; linarith [(abs_lt.1 h3).2])
        (by rw [h2]; linarith [(abs_lt.1 h3).1])]
      field_simp
      ring
    simpa only [h4] using h1
  · exact hd.comp (fun w hw => (hgd (hslit hw.1.le hw.2.le)).differentiableWithinAt) fun w hw =>
      ⟨hre_lt hw.2.le, by
        rw [habs, ← hsθ]
        exact mul_lt_mul_of_pos_left (abs_arg_lt_pi_div_two_iff.2 (.inl hw.1)) (by linarith)⟩
  · exact hcont.comp (fun w hw => (hgd (hslit hw.1 hw.2)).continuousAt.continuousWithinAt)
      fun w hw => ⟨hre_lt hw.2, him_le hw.1⟩
  · -- the edges
    intro w hw hw'
    have h4 : |arg w| = Real.pi / 2 := by
      refine le_antisymm (abs_arg_le_pi_div_two_iff.2 hw.ge) (not_lt.1 fun h => ?_)
      rcases abs_arg_lt_pi_div_two_iff.1 h with h | h
      · exact h.ne' hw
      · exact slitPlane_ne_zero (hslit hw.ge hw') h
    refine (hedge _ (hre_lt hw') (by rw [habs, h4, hsθ])).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        ((norm_nonneg _).trans (hM z hz hz'.le)))
    have h5 : Real.exp (-a) * ‖w‖ ≤ Real.exp (-(g w).re) := by
      rw [← Real.exp_log (by linarith : 0 < ‖w‖), ← Real.exp_add, hre]
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_nonneg hw'])
    nlinarith
  · rw [exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    rw [h2]
    exact ⟨by linarith [(abs_lt.1 h3).2], by linarith [(abs_lt.1 h3).1]⟩
  · rw [norm_exp]
    refine Real.one_le_exp ?_
    rw [div_ofReal_re]
    exact div_nonneg (by simpa using hza.le) (by linarith)

end MolecularGround
