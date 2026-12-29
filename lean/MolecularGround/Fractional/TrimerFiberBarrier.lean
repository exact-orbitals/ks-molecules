module

public import MolecularGround.Fractional.TrimerOrthogonalFiber

/-! The logarithmic radial correction tends uniformly to zero on the
bounded comparison window. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

variable {D : ℝ} (g : EquilateralTrimer D)

def taggedCorrection (κ : ℝ) (x : R3) :=
  ∑ i, nearestCorrection (2/log D) (1/D^2) (dist x (g.position i)) * shiftedSite g κ x i

def TaggedBarrierComparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g,
      ∃ u : Fin 3 → TaggedSpace 2, Orthonormal ℝ u ∧
        ∀ᵐ x, ‖x‖ ≤ 12*D → (∀ i, log D ≤ dist x (g.position i)) →
        ‖taggedFiber P.neutral x - ∑ i, (shiftedSite g P.neutralRate x i / √π) • u i‖ ≤
          C * taggedCorrection g P.neutralRate x ∧
        ‖taggedFiber P.ion x‖ ≤ C * ((∑ i, shiftedSite g P.ionRate x i) +
          taggedCorrection g P.ionRate x)

lemma eventually_window_log :
    ∀ᶠ D : ℝ in atTop, log D ≤ D/4 := by
  filter_upwards [isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/4 by norm_num),
    eventually_ge_atTop 1] with D h hD
  simp only [id,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hD),
    abs_of_nonneg (show 0 ≤ D by linarith)] at h
  linarith

lemma eventually_taggedCorrection {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ j, ‖g.position j‖ ≤ D) →
      ∀ x ∈ middleWindow g, ∀ κ, taggedCorrection g κ x ≤ δ * ∑ i, shiftedSite g κ x i := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (4/δ)),
    eventually_ge_atTop (26/δ),eventually_ge_atTop 4] with D hl hD hd₀ g hg x hx κ
  have hD₀ : 0 < D := by linarith
  have hl₀ : 0 < log D := lt_of_lt_of_le (by positivity) hl
  have ha : 2/log D ≤ δ/2 := (div_le_iff₀ hl₀).mpr (by linarith [(div_le_iff₀ hd).mp hl])
  rw [taggedCorrection,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hr,hr'⟩ := window_dist hd₀ hg hx i
  have hr₀ : 0 < dist x (g.position i) := by linarith
  apply mul_le_mul_of_nonneg_right _ (radialSiteWeight_pos hr₀).le
  have hb : 1/D^2 * dist x (g.position i) ≤ δ/2 := by
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hD) hD₀.le]
  unfold nearestCorrection
  linarith [one_div_pos.mpr hr₀]

theorem TaggedBarrierComparison.orthogonal (h : TaggedBarrierComparison) :
    OrthogonalFiberComparison := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*2,by positivity,fun δ hd => ?_⟩
  have hδ : C * (δ/(C+1)) ≤ δ := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  filter_upwards [h,eventually_window_log,eventually_ge_atTop 4,
    eventually_taggedCorrection (δ := δ/(C+1)) (by positivity),
    eventually_taggedCorrection (δ := 1) (by norm_num)] with D hh hl hD hn hi g hg P
  obtain ⟨u,hu,hf⟩ := hh g hg P
  refine ⟨u,hu,?_⟩
  filter_upwards [hf] with x hx hw
  obtain ⟨h₁,h₂⟩ := hx hw.1 (fun i => hl.trans (hw.2 i))
  constructor
  · refine h₁.trans ((mul_le_mul_of_nonneg_left (hn g hg x hw P.neutralRate) hC).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right hδ (Finset.sum_nonneg fun i _ => ?_)
    exact (radialSiteWeight_pos (lt_of_lt_of_le zero_lt_one (window_dist hD hg hw i).1)).le
  · refine h₂.trans ((mul_le_mul_of_nonneg_left (add_le_add_right (hi g hg x hw P.ionRate) _) hC).trans ?_)
    exact le_of_eq (by ring)

theorem TaggedBarrierComparison.centered (h : TaggedBarrierComparison) :
    CenteredBridgeComparison := h.orthogonal.centered

end MolecularGround.Fractional.Trimer
