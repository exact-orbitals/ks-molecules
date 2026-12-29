module

public import MolecularGround.Fractional.TrimerNeutralExteriorComparison

/-! Scalar comparison on two overlapping closed regions. -/

open Filter Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private lemma positive_global_max {K : Set R3} (hK : IsClosed K) {u b : R3 → ℝ}
    (hu : Continuous u) (hb : ContinuousOn b K) (hp : ∀ x ∈ K, 0 ≤ b x)
    (hDecay : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → u x < ε)
    {x : R3} (hx : x ∈ K) (hv : 0 < (u-b) x) :
    ∃ y ∈ K, 0 < (u-b) y ∧ IsMaxOn (u-b) K y := by
  obtain ⟨S,hS⟩ := hDecay _ hv
  let L := max S ‖x‖
  have hc := (isCompact_closedBall (0:R3) L).inter_left hK
  have hxK : x ∈ K ∩ Metric.closedBall 0 L := ⟨hx,by
    rw [Metric.mem_closedBall,dist_zero_right];exact le_max_right _ _⟩
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hxK⟩
    ((hu.continuousOn.sub hb).mono inter_subset_left : ContinuousOn (u-b) _)
  refine ⟨y,hy.1,hv.trans_le (hm hxK),?_⟩
  intro z hz
  rcases le_total ‖z‖ L with h|h
  · exact hm ⟨hz,by rwa [Metric.mem_closedBall,dist_zero_right]⟩
  · exact (sub_le_self _ (hp z hz)).trans ((hS z ((le_max_left _ _).trans h)).le.trans (hm hxK))

lemma overlapping_comparison {d u b c : R3 → ℝ} {r a t : ℝ}
    (hd : Continuous d) (hu : Continuous u)
    (hDecay : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → u x < ε)
    (hra : r ≤ a) (hat : a ≤ t)
    (hb : ContinuousOn b {x | r ≤ d x ∧ d x ≤ t})
    (hc : ContinuousOn c {x | a ≤ d x})
    (hb₀ : ∀ x, r ≤ d x → d x ≤ t → 0 ≤ b x)
    (hc₀ : ∀ x, a ≤ d x → 0 ≤ c x)
    (hInner : ∀ x, r < d x → d x < t → b x < u x → ¬ IsLocalMax (u-b) x)
    (hOuter : ∀ x, a < d x → c x < u x → ¬ IsLocalMax (u-c) x)
    (hr : ∀ x, d x = r → u x ≤ b x)
    (ha : ∀ x, d x = a → b x ≤ c x)
    (ht : ∀ x, d x = t → c x < b x) :
    (∀ x, r ≤ d x → d x ≤ t → u x ≤ b x) ∧ (∀ x, a ≤ d x → u x ≤ c x) := by
  have hOuter' (x : R3) (hx : a ≤ d x) (hp : c x < u x) :
      ∃ y, d y = a ∧ (u-c) x ≤ (u-b) y := by
    obtain ⟨y,hy,hpos,hm⟩ := positive_global_max (isClosed_le continuous_const hd)
      hu hc hc₀ hDecay hx (sub_pos.mpr hp)
    have he : d y = a := by
      refine Eq.symm (eq_of_le_of_not_lt hy fun h => hOuter y h (sub_pos.mp hpos) ?_)
      exact hm.isLocalMax (hd.continuousAt.preimage_mem_nhds (Ici_mem_nhds h))
    exact ⟨y,he,(hm hx).trans (sub_le_sub_left (ha y he) _)⟩
  have hI (x : R3) (hx : r ≤ d x) (hx' : d x ≤ t) : u x ≤ b x := by
    by_contra! h
    obtain ⟨y,hy,hpos,hm⟩ := positive_global_max
      ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const))
      hu hb (fun z hz => hb₀ z hz.1 hz.2) hDecay (x := x) ⟨hx,hx'⟩ (sub_pos.mpr h)
    have hyr : r < d y := lt_of_le_of_ne hy.1 fun he =>
      (sub_pos.mp hpos).not_ge (hr y he.symm)
    rcases lt_or_eq_of_le hy.2 with hyt|hyt
    · exact hInner y hyr hyt (sub_pos.mp hpos) (hm.isLocalMax
        (inter_mem (hd.continuousAt.preimage_mem_nhds (Ici_mem_nhds hyr))
          (hd.continuousAt.preimage_mem_nhds (Iic_mem_nhds hyt))))
    · have hlt := ht y hyt
      obtain ⟨z,hz,hz'⟩ := hOuter' y (hat.trans_eq hyt.symm) (hlt.trans (sub_pos.mp hpos))
      exact (sub_lt_sub_left hlt (u y)).not_ge (hz'.trans (hm ⟨hra.trans_eq hz.symm,hz.le.trans hat⟩))
  refine ⟨hI,fun x hx => le_of_not_gt fun h => ?_⟩
  obtain ⟨y,hy,hm⟩ := hOuter' x hx h
  exact (sub_pos.mpr h).not_ge (hm.trans (sub_nonpos.mpr (hI y (hra.trans_eq hy.symm)
    (hy.le.trans hat))))

lemma no_scalar_positive_max {u b : R3 → ℝ} {x : R3} {V : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hb : ContDiffAt ℝ 2 b x)
    (hL : 2 * V * u x ≤ Δ u x) (hU : Δ b x ≤ 2 * V * b x)
    (hV : 0 < V) (h : b x < u x) : ¬ IsLocalMax (u-b) x := by
  intro hm
  have hΔ : Δ (u-b) x ≤ 0 := by
    have H := gaugeDrift_nonpos_at_localMax (w := fun _ => (1 : ℝ))
      (hu.sub hb) hm
    simpa [gaugeDrift,partialDeriv,Pi.sub_def] using H
  rw [ContDiffAt.laplacian_sub hu hb] at hΔ
  linarith only [hL,hU,hΔ,mul_lt_mul_of_pos_left h hV]

end MolecularGround.Fractional.ReciprocalCrossing
