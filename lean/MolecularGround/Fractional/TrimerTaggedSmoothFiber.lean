module

public import MolecularGround.Fractional.TrimerTaggedFiber
public import MolecularGround.Analysis.OneElectronConfig

/-! Compact configuration tests give continuous tagged vectors in spectator L². -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem continuous_putAt_left (j : Fin (n + 1)) (z : Config n) :
    Continuous (fun x : R3 => putAt j x z) := by
  let e := oneLeaves j
  exact (e.joinL.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)).comp
    (oneConfig.continuous.prodMk continuous_const)

private theorem continuous_putAt_right (j : Fin (n + 1)) (x : R3) :
    Continuous (fun z : Config n => putAt j x z) := by
  let e := oneLeaves j
  exact (e.joinL.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)).comp
    (continuous_const.prodMk continuous_id)

theorem taggedMemLp_test (j : Fin (n + 1)) {v : Config (n + 1) → H}
    (hv : IsTest v) (x : R3) : MemLp (fun z => v (putAt j x z)) 2 volume := by
  let e := oneLeaves j
  have hc := hv.smooth.continuous.comp (continuous_putAt_right j x)
  have hSupp : HasCompactSupport (fun z => v (putAt j x z)) := by
    refine HasCompactSupport.intro (hv.compact.isCompact.image e.continuous_staying) fun z hz => ?_
    by_contra hn
    exact hz ⟨putAt j x z, subset_tsupport v hn, e.staying_join _ _⟩
  exact hc.memLp_of_hasCompactSupport hSupp

/-- The unscaled spectator fiber of a configuration function with a compact
smooth representative, as an (L^2) vector. -/
def smoothTaggedFiber (j : Fin (n + 1)) {v : Config (n + 1) → H}
    (hv : IsTest v) (x : R3) : Lp H 2 (volume : Measure (Config n)) :=
  (taggedMemLp_test j hv x).toLp (fun z => v (putAt j x z))

theorem smoothTaggedFiber_coe (j : Fin (n + 1)) {v : Config (n + 1) → H}
    (hv : IsTest v) (x : R3) :
    ⇑(smoothTaggedFiber j hv x) =ᵐ[volume] fun z => v (putAt j x z) :=
  (taggedMemLp_test j hv x).coeFn_toLp

/-- Continuity in the full spectator Hilbert norm follows by a compact
spectator support common to all tagged positions. -/
theorem smoothTaggedFiber_continuous (j : Fin (n + 1)) {v : Config (n + 1) → H}
    (hv : IsTest v) : Continuous (smoothTaggedFiber j hv) := by
  let e := oneLeaves j
  let K := e.staying '' tsupport v
  have hK : IsCompact K := hv.compact.isCompact.image e.continuous_staying
  obtain ⟨M, hM⟩ := hv.compact.exists_bound_of_continuous hv.smooth.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hZero (x : R3) (z : Config n) (hz : z ∉ K) : v (putAt j x z) = 0 := by
    by_contra hn
    exact hz ⟨putAt j x z, subset_tsupport v hn, e.staying_join _ _⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hInt (y : R3) : dist (smoothTaggedFiber j hv y) (smoothTaggedFiber j hv x) ^ 2 =
      ∫ z, ‖v (putAt j y z) - v (putAt j x z)‖ ^ 2 := by
    rw [dist_eq_norm]
    change ‖(taggedMemLp_test j hv y).toLp _ - (taggedMemLp_test j hv x).toLp _‖ ^ 2 = _
    rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm_sq
      ((taggedMemLp_test j hv y).sub (taggedMemLp_test j hv x))]
    rfl
  have hDom : Tendsto (fun y : R3 => ∫ z, ‖v (putAt j y z) - v (putAt j x z)‖ ^ 2)
      (𝓝 x) (𝓝 0) := by
    have hm (y : R3) := ((hv.smooth.continuous.comp (continuous_putAt_right j y)).sub
      (hv.smooth.continuous.comp (continuous_putAt_right j x))).norm.pow 2
    have hKInt : Integrable (K.indicator (fun _ => (2 * M) ^ 2)) :=
      (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
    have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 x) (f := fun _ => (0 : ℝ))
      (K.indicator (fun _ => (2 * M) ^ 2))
      (.of_forall fun y => (hm y).aestronglyMeasurable) ?_ hKInt ?_
    · simpa using h
    · exact .of_forall fun y => ae_of_all _ fun z => by
        by_cases hz : z ∈ K
        · change ‖‖v (putAt j y z) - v (putAt j x z)‖ ^ 2‖ ≤ K.indicator (fun _ => (2 * M) ^ 2) z
          rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hM (putAt j y z)
          have h2 := hM (putAt j x z)
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith only [h1, h2])) 2
        · simp [indicator_of_notMem hz, hZero _ _ hz]
    · exact ae_of_all _ fun z => by
        have hy := ((hv.smooth.continuous.comp (continuous_putAt_left j z)).continuousAt
          (x := x)).tendsto
        simpa using (hy.sub_const (v (putAt j x z))).norm.pow 2
  have hRoot := hDom.sqrt
  simpa only [Real.sqrt_zero, ← hInt, Real.sqrt_sq dist_nonneg] using hRoot

end MolecularGround.Fractional.ReciprocalCrossing
