module

public import MolecularGround.Fractional.TrimerTaggedConfigurationEmbedding
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Exact global L² bounds for the configuration wave as a function of its
tagged coordinate with values in the spectator Hilbert space. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Slicing the configuration representative agrees with the spectator
Hilbert vector for almost every tagged coordinate. -/
theorem configurationTaggedFiber_coe_ae (j : Fin (n + 1)) {f : Config (n + 1) → H}
    (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, ⇑(configurationTaggedFiber j f x) =ᵐ[volume] fun z => f (putAt j x z) := by
  filter_upwards [measurePreserving_oneAt.quasiMeasurePreserving.ae ((oneLeaves j).memLp_join hf)]
    with x hx
  change MemLp (fun z => f (putAt j x z)) 2 volume at hx
  simpa only [configurationTaggedFiber, dite_eq_left hx] using hx.coeFn_toLp

/-- Exact equality of the squared norms before and after taking the currying
in the tagged coordinate. -/
theorem configurationTaggedFiber_integrable_norm_sq (j : Fin (n + 1))
    {f : Config (n + 1) → H} (hf : MemLp f 2 volume) :
    Integrable (fun x => ‖configurationTaggedFiber j f x‖ ^ 2) ∧
      (∫ x, ‖configurationTaggedFiber j f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let e := oneLeaves j
  obtain ⟨-, hI, hE⟩ := e.integral_join (hf.integrable_norm_pow two_ne_zero)
  have hι := measurePreserving_oneAt.integrable_comp_of_integrable hI
  have hEq : (fun x => ‖configurationTaggedFiber j f x‖ ^ 2) =ᵐ[volume]
      (fun x => ∫ z, ‖f (putAt j x z)‖ ^ 2) := by
    filter_upwards [measurePreserving_oneAt.quasiMeasurePreserving.ae (e.memLp_join hf)]
      with x hx
    change MemLp (fun z => f (putAt j x z)) 2 volume at hx
    rw [configurationTaggedFiber, dite_eq_left hx, Lp.norm_toLp, toReal_eLpNorm_sq hx]
  refine ⟨hι.congr hEq.symm, (integral_congr_ae hEq).trans ?_⟩
  rw [← hE, ← measurePreserving_oneAt.map_eq,
    integral_map measurePreserving_oneAt.measurable.aemeasurable
      (by rw [measurePreserving_oneAt.map_eq]; exact hI.aestronglyMeasurable)]
  rfl

omit [InnerProductSpace ℝ H] in
/-- Currying commutes with subtraction on its full-measure domain. -/
theorem configurationTaggedFiber_sub_ae (j : Fin (n + 1))
    {f g : Config (n + 1) → H} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (fun x => configurationTaggedFiber j f x - configurationTaggedFiber j g x) =ᵐ[volume]
      configurationTaggedFiber j (f-g) := by
  filter_upwards [configurationTaggedFiber_coe_ae j hf, configurationTaggedFiber_coe_ae j hg,
    configurationTaggedFiber_coe_ae j (hf.sub hg)] with x hfx hgx hfgx
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (configurationTaggedFiber j f x) (configurationTaggedFiber j g x),
    hfx, hgx, hfgx] with z he hF hG hFG
  simp only [he, Pi.sub_apply, hF, hG, hFG]

/-- A configuration L² function gives a Bochner L² function of the tagged
coordinate with values in spectator L². -/
theorem configurationTaggedFiber_memLp (j : Fin (n + 1)) {f : Config (n + 1) → H}
    (hf : MemLp f 2 volume) : MemLp (configurationTaggedFiber j f) 2 volume := by
  let μ : Measure (Config (n+1)) := volume
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((Lp.dense_hasCompactSupport_contDiff (μ := μ) (F := H) (p := 2) (by norm_num)) (hf.toLp f))
  choose v he hvC hvS using hw
  have h0 : L2Limit univ v f :=
    (L2Limit.of_tendsto hlim).congr_ae (fun k => (he k).symm) hf.coeFn_toLp.symm
  obtain ⟨φ, hφ, hφae⟩ := exists_taggedSliceLimit j h0
  have hc (k : ℕ) : Continuous (configurationTaggedFiber j (v k)) := by
    have ht : IsTest (v k) := ⟨hvS k,hvC k⟩
    have heq : configurationTaggedFiber j (v k) = smoothTaggedFiber j ht := by
      funext x
      rw [configurationTaggedFiber, dite_eq_left (taggedMemLp_test j ht x)]
      rfl
    rw [heq]
    exact smoothTaggedFiber_continuous j ht
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun k => (hc (φ k)).aestronglyMeasurable) hφae
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (configurationTaggedFiber_integrable_norm_sq j hf).1

/-- Strong configuration convergence gives strong Bochner convergence
of the tagged fibres with the same rate. -/
theorem configurationTaggedFiber_l2Limit (j : Fin (n + 1)) {f : Config (n + 1) → H}
    {v : ℕ → Config (n + 1) → H} (h : L2Limit univ v f) :
    L2Limit univ (fun k => configurationTaggedFiber j (v k)) (configurationTaggedFiber j f) := by
  refine L2Limit.of_integral_sq_sub (fun k => configurationTaggedFiber_memLp j (h.memLp k))
    (configurationTaggedFiber_memLp j h.memLp_limit) (h.tendsto_integral_sq_sub.congr fun k => ?_)
  rw [integral_congr_ae ((configurationTaggedFiber_sub_ae j (h.memLp k) h.memLp_limit).mono
    fun x hx => congrArg (fun t => ‖t‖ ^ 2) hx)]
  exact (configurationTaggedFiber_integrable_norm_sq j ((h.memLp k).sub h.memLp_limit)).2.symm

end MolecularGround.Fractional.ReciprocalCrossing
