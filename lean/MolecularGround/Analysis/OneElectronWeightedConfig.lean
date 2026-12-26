module

public import MolecularGround.Analysis.OneElectronConfig
public import MolecularGround.Analysis.BoundedGradient
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Functions of one electron with a weight

Functions in `H²` with a weight on the configurations of one electron, as continuous functions on
`ℝ³`.
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section
namespace MolecularGround

/-- A function in `H²` of the configuration of one electron is a function in `H²(ℝ³)`. -/
lemma HasH2Laplacian.reindex_oneConfig {f l : Config 1 → ℂ}
    {g : Fin 1 × Fin 3 → Config 1 → ℂ} (h : HasH2Laplacian f g l) :
    HasH2Laplacian (f ∘ oneConfig) (fun i => g (oneCoord i) ∘ oneConfig) (l ∘ oneConfig) := by
  refine ⟨h.hasH1Gradient.reindex oneCoord,h.memLp_laplacian.comp_measurePreserving oneConfig.measurePreserving,fun η hη => ?_⟩
  have hζ : IsTest (fun y => η (oneConfig.symm y)) :=
    ⟨hη.smooth.comp oneConfig.symm.contDiff,hη.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
  have hh := h.weak _ hζ
  rw [← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding,
    ← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding] at hh
  have hLap (x : R3) : Δ (fun y => η (oneConfig.symm y)) (oneConfig x) = Δ η x := by
    rw [show oneConfig.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord.symm from LinearIsometryEquiv.piLpCongrLeft_symm oneCoord,
      laplacian_reindex oneCoord.symm hη.smooth]
    exact congrArg (Δ η) (oneConfig.symm_apply_apply x)
  simpa only [Function.comp_apply,oneConfig.symm_apply_apply,hLap] using hh

/-- The same with a weight, in the continuous representative. -/
lemma IsWeightedH2.exists_oneConfig_continuous {b : ℝ} {f : Config 1 → ℂ}
    (hf : IsWeightedH2 b f) :
    ∃ u : R3 → ℂ, Continuous u ∧ IsWeightedH2 b u ∧ u =ᵐ[volume] f ∘ oneConfig := by
  obtain ⟨hw,g,l,hgl,hl⟩ := hf
  let F := f ∘ oneConfig
  let L := l ∘ oneConfig
  have h := hgl.reindex_oneConfig
  obtain ⟨u,huc,huF⟩ := h.exists_continuous_representative
  have hmem : MemLp (fun x : R3 => Real.exp (b*‖x‖) • F x) 2 volume := by
    have hh := hw.comp_measurePreserving oneConfig.measurePreserving
    have he : (fun x => Real.exp (b*‖x‖) • f x) ∘ oneConfig = fun x : R3 => Real.exp (b*‖x‖) • F x := by
      funext x
      simp only [F,Function.comp_apply,LinearIsometryEquiv.norm_map]
    rwa [he] at hh
  have hlmem : MemLp (fun x : R3 => Real.exp (b*‖x‖) • L x) 2 volume := by
    have hh := hl.comp_measurePreserving oneConfig.measurePreserving
    have he : (fun x => Real.exp (b*‖x‖) • l x) ∘ oneConfig = fun x : R3 => Real.exp (b*‖x‖) • L x := by
      funext x
      simp only [L,Function.comp_apply,LinearIsometryEquiv.norm_map]
    rwa [he] at hh
  have h2u : HasH2Laplacian u (fun i => g (oneCoord i) ∘ oneConfig) L :=
    ⟨h.hasH1Gradient.congr_ae huF,h.memLp_laplacian,fun η hη => by
      rw [← h.weak η hη]
      exact integral_congr_ae (huF.mono fun x hx => by change Δ η x • u x = Δ η x • F x; rw [hx])⟩
  have hweight : (fun x : R3 => Real.exp (b*‖x‖) • F x) =ᵐ[volume] fun x => Real.exp (b*‖x‖) • u x := by
    filter_upwards [huF] with x hx
    rw [hx]
  exact ⟨u,huc,⟨hmem.ae_eq hweight,_,L,h2u,hlmem⟩,huF⟩

/-- If a function of one electron vanishes when the electron is at `p`, then its continuous
representative is zero at `p`. -/
lemma VanishesWhen.oneConfig_zero {f : Config 1 → ℂ} {u : R3 → ℂ}
    (hv : VanishesWhen (0:Fin 1) 0 f) (hu : Continuous u)
    (hae : u =ᵐ[volume] f ∘ oneConfig) (hLp : MemLp u 2 volume) : u 0 = 0 := by
  have hlim : Tendsto (fun r : ℝ => (∫ x in ball (0:R3) r, ‖u x‖^2)/r^3)
      (𝓝[>] 0) (𝓝 0) := by
    apply hv.congr
    intro r
    congr 1
    have he : (oneConfig : R3 → Config 1) ⁻¹' {x | dist (pos x 0) 0 < r} = ball 0 r := by
      ext x
      simp [mem_ball,pos_oneConfig]
    have hs : MeasurableSet {x : Config 1 | dist (pos x 0) 0 < r} :=
      measurableSet_lt (continuous_dist.comp (continuous_pos 0 |>.prodMk continuous_const)).measurable measurable_const
    rw [← integral_indicator hs,← integral_indicator measurableSet_ball,
      ← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    have hiff : oneConfig x ∈ {x : Config 1 | dist (pos x 0) 0 < r} ↔ x ∈ ball (0:R3) r := by
      simp [mem_ball,pos_oneConfig]
    by_cases h : x ∈ ball (0:R3) r
    · simp only [Function.comp_apply,Set.indicator_of_mem h,Set.indicator_of_mem (hiff.2 h)]
      exact congrArg (fun z : ℂ => ‖z‖^2) hx.symm
    · have hno : oneConfig x ∉ {y : Config 1 | dist (pos y 0) 0 < r} := fun h' => h (hiff.1 h')
      rw [Set.indicator_of_notMem hno,Set.indicator_of_notMem h]
  by_contra hz
  let a := ‖u 0‖/2
  have ha : 0 < a := by dsimp [a]; exact half_pos (norm_pos_iff.2 hz)
  have hnear : ∀ᶠ x in 𝓝 (0:R3), a < ‖u x‖ :=
    (hu.continuousAt.norm).eventually (lt_mem_nhds (by dsimp [a]; linarith [norm_pos_iff.2 hz]))
  obtain ⟨δ,hδ,hball⟩ := eventually_nhds_iff_ball.1 hnear
  let M := volume.real (ball (0:R3) 1)
  have hM : 0 < M := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, a^2*M ≤ (∫ x in ball (0:R3) r, ‖u x‖^2)/r^3 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ)] with r hr hrδ
    have hr' : 0 < r := hr
    have hmono := setIntegral_mono_on (integrableOn_const (s:=ball (0:R3) r) (by exact measure_ball_lt_top.ne))
      (hLp.integrable_norm_pow two_ne_zero).integrableOn measurableSet_ball
      (fun x hx => pow_le_pow_left₀ ha.le (hball x (ball_subset_ball hrδ.le hx)).le 2)
    have hvol : volume.real (ball (0:R3) r) = r^3*M := by
      rw [Measure.real,Measure.addHaar_ball volume 0 hr'.le,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [M,Measure.real]
    rw [setIntegral_const,hvol,smul_eq_mul] at hmono
    exact (le_div_iff₀ (pow_pos hr' 3)).2 (by nlinarith)
  have hc := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hevent
  exact (not_le_of_gt (mul_pos (sq_pos_of_pos ha) hM)) hc

end MolecularGround
