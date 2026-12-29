module

public import MolecularGround.Fractional.TrimerBridgeChord

/-! The one-dimensional strip estimate underpinning odd Sobolev
restriction at a mirror boundary. -/

open MeasureTheory
open scoped Interval

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- An absolutely continuous normal slice with zero trace at the mirror
has strip mass bounded by its gradient mass times half the squared strip
width. This is the cutoff-cost estimate needed for odd extension. -/
theorem dirichlet_strip_mass_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u du : ℝ → H} {δ : ℝ} (hδ : 0 < δ)
    (hL : MemLp du 2 (volume.restrict (Set.Ioc 0 δ)))
    (hf : ∀ s ∈ Set.Icc 0 δ, (∫ x in Set.Ioc 0 s, du x) = u s)
    (hU : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Ioc 0 δ)) :
    (∫ s in Set.Ioc 0 δ, ‖u s‖ ^ 2) ≤ (δ ^ 2 / 2) * ∫ x in Set.Ioc 0 δ, ‖du x‖ ^ 2 := by
  let Q := ∫ x in Set.Ioc 0 δ, ‖du x‖ ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hh (s : ℝ) (hs : s ∈ Set.Ioc 0 δ) : ‖u s‖ ^ 2 ≤ s * Q := by
    have hsub : Set.Ioc 0 s ⊆ Set.Ioc 0 δ := fun _ hx => ⟨hx.1, hx.2.trans hs.2⟩
    have hLs : MemLp du 2 (volume.restrict (Set.Ioc 0 s)) :=
      hL.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hFTC : (∫ x in Set.Ioc 0 s, du x) = u s - 0 := by
      rw [sub_zero]
      exact hf s ⟨hs.1.le, hs.2⟩
    have hR : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ioc 0 s)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) s)) :=
        isFiniteMeasure_restrict.2 (by simp)
      exact memLp_const _
    have h := weighted_bridge_chord (w := fun _ => 1) (a := 0) (b := s) (za := 0) (zb := u s)
      (ae_of_all _ fun _ => one_pos) (by simpa using hLs.norm) (by simpa using hR) hFTC
    have hsize : (∫ x in Set.Ioc 0 s, (1 : ℝ)) = s := by simp [hs.1.le]
    have hc : (∫ x in Set.Ioc 0 s, ‖du x‖ ^ 2) ≤ Q :=
      setIntegral_mono_set (hL.integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ hsub)
    simp only [sub_zero, one_mul, inv_one, hsize] at h
    exact (h.trans (mul_le_mul_of_nonneg_right hc hs.1.le)).trans_eq (mul_comm _ _)
  have hId : IntegrableOn (fun s : ℝ => s) (Set.Ioc 0 δ) :=
    (continuous_id.intervalIntegrable 0 δ).1
  have hIt := integral_mono_ae hU (hId.mul_const Q)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hh))
  have hs : (∫ x in Set.Ioc 0 δ, x) = δ ^ 2 / 2 := by
    rw [← intervalIntegral.integral_of_le hδ.le, integral_id]
    ring
  change (∫ s in Set.Ioc 0 δ, ‖u s‖ ^ 2) ≤ _ at hIt
  rw [integral_mul_const, hs] at hIt
  exact hIt

end MolecularGround.Fractional
