module

public import MolecularGround.Fractional.TrimerTaggedKatoPointwise
public import MolecularGround.Analysis.TraceBound
public import MolecularGround.Analysis.SecondOrder

/-! Distributional Kato inequality for an inhomogeneous tagged Hilbert equation. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem softNorm_le_add (ε : ℝ) (u v : H) :
    taggedSoftNorm ε u ≤ taggedSoftNorm ε v + ‖u-v‖ := by
  have hsq := Real.sq_sqrt (show 0 ≤ ‖v‖^2 + ε^2 by positivity)
  have hle := norm_le_taggedSoftNorm ε v
  have ht : ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
    calc
      ‖u‖ = ‖v + (u-v)‖ := by rw [add_comm v, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  unfold taggedSoftNorm at hle ⊢
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith only [hsq, hs, mul_nonneg (sub_nonneg.mpr hle) (norm_nonneg (u-v))]

omit [CompleteSpace H] in
private theorem softNorm_sub_le (ε : ℝ) (u v : H) :
    ‖taggedSoftNorm ε u - taggedSoftNorm ε v‖ ≤ ‖u-v‖ := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h := softNorm_le_add ε v u
    rw [norm_sub_rev v u] at h
    linarith
  · linarith [softNorm_le_add ε u v]

omit [CompleteSpace H] in
private theorem softNorm_le_norm_add_abs (ε : ℝ) (u : H) :
    taggedSoftNorm ε u ≤ ‖u‖ + |ε| := by
  simpa [taggedSoftNorm, Real.sqrt_sq_eq_abs, add_comm] using softNorm_le_add ε u 0

omit [CompleteSpace H] in
private theorem abs_div_softNorm_le (ε : ℝ) (u l : H) :
    |⟪u,l⟫_ℝ / taggedSoftNorm ε u| ≤ ‖l‖ := by
  have hs : 0 ≤ taggedSoftNorm ε u := Real.sqrt_nonneg _
  rw [abs_div, abs_of_nonneg hs]
  calc
    |⟪u,l⟫_ℝ| / taggedSoftNorm ε u ≤ (‖u‖ * ‖l‖) / taggedSoftNorm ε u :=
      div_le_div_of_nonneg_right (abs_real_inner_le_norm u l) (Real.sqrt_nonneg _)
    _ ≤ ‖l‖ := div_le_of_le_mul₀ (Real.sqrt_nonneg _) (norm_nonneg _)
      ((mul_le_mul_of_nonneg_right (norm_le_taggedSoftNorm ε u) (norm_nonneg l)).trans_eq
        (mul_comm _ _))

omit [CompleteSpace H] in
private theorem taggedSoftNorm_integrable {u : R3 → H} (hu : MemLp u 2 volume)
    (ε : ℝ) {η : R3 → ℝ} (hη : IsTest η) :
    Integrable fun x => η x * taggedSoftNorm ε (u x) := by
  have hc : Continuous (taggedSoftNorm ε : H → ℝ) := by unfold taggedSoftNorm; fun_prop
  have hI := (L2Limit.integrable_smul hη.memLp.abs hu.norm).add
    ((hη.smooth.continuous.integrable_of_hasCompactSupport hη.compact).abs.mul_const |ε|)
  refine hI.mono' (hη.smooth.continuous.aestronglyMeasurable.mul
      (hc.comp_aestronglyMeasurable hu.aestronglyMeasurable)) (.of_forall fun x => ?_)
  change ‖η x * taggedSoftNorm ε (u x)‖ ≤ |η x| * ‖u x‖ + |η x| * |ε|
  have hs : 0 ≤ taggedSoftNorm ε (u x) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, ← mul_add]
  exact mul_le_mul_of_nonneg_left (softNorm_le_norm_add_abs ε (u x)) (abs_nonneg _)

private theorem regularized_Kato {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {η : R3 → ℝ} (hη : IsTest η) (hη0 : ∀ x, 0 ≤ η x)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, η x * (⟪u x,l x⟫_ℝ / taggedSoftNorm ε (u x))) ≤
      ∫ x, Δ η x * taggedSoftNorm ε (u x) := by
  obtain ⟨v, M, hv, he⟩ := hu.exists_testLimit
  obtain ⟨φ, hφ, hvae⟩ := hv.limit.exists_subseq
  have hvs : L2Limit univ (fun k => v (φ k)) u :=
    .of_integral_sq_sub (fun k => hv.limit.memLp (φ k)) hv.limit.memLp_limit
      (hv.limit.tendsto_integral_sq_sub.comp hφ.tendsto_atTop)
  have hl := hv.laplacian.congr_ae (fun _ => ae_eq_rfl) he
  have hls : L2Limit univ (fun k => Δ (v (φ k))) l :=
    .of_integral_sq_sub (fun k => hl.memLp (φ k)) hl.memLp_limit
      (hl.tendsto_integral_sq_sub.comp hφ.tendsto_atTop)
  let q : H → H := fun a => (taggedSoftNorm ε a)⁻¹ • a
  have hc : Continuous q :=
    ((taggedSoftNorm_smooth (H := H) hε).continuous.inv₀
      (fun a => (taggedSoftNorm_pos hε a).ne')).smul continuous_id
  have hq (a : H) : ‖q a‖ ≤ 1 := by
    rw [show q a = _ from rfl, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (taggedSoftNorm_pos hε a), ← div_eq_inv_mul,
      div_le_one (taggedSoftNorm_pos hε a)]
    exact norm_le_taggedSoftNorm ε a
  have hQ : L2Limit univ (fun k x => η x • q (v (φ k) x)) (fun x => η x • q (u x)) :=
    L2Limit.of_dominated hη.memLp.abs (fun k =>
      hη.smooth.continuous.aestronglyMeasurable.smul
        (hc.comp_aestronglyMeasurable (hvs.memLp k).aestronglyMeasurable))
      (fun k => .of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hq _) (abs_nonneg (η x))).trans_eq (mul_one _))
      (hvae.mono fun x hx => ((hc.tendsto _).comp hx).const_smul _)
  have hRight := hQ.integral_inner hls
  have hRight' : Tendsto
      (fun k => ∫ x, η x * (⟪v (φ k) x, Δ (v (φ k)) x⟫_ℝ / taggedSoftNorm ε (v (φ k) x)))
      atTop (𝓝 (∫ x, η x * (⟪u x,l x⟫_ℝ / taggedSoftNorm ε (u x)))) := by
    simpa only [q, real_inner_smul_left, div_eq_inv_mul, mul_assoc] using hRight
  obtain ⟨hvi, hvt⟩ := tendsto_integral_mul_norm_sub hvs hη.laplacian.memLp.abs
  have hLeft : Tendsto (fun k => ∫ x, Δ η x * taggedSoftNorm ε (v (φ k) x))
      atTop (𝓝 (∫ x, Δ η x * taggedSoftNorm ε (u x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hvt
    rw [← integral_sub (taggedSoftNorm_integrable (hvs.memLp k) ε hη.laplacian)
      (taggedSoftNorm_integrable hvs.memLp_limit ε hη.laplacian)]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (((taggedSoftNorm_integrable (hvs.memLp k) ε hη.laplacian).sub
        (taggedSoftNorm_integrable hvs.memLp_limit ε hη.laplacian)).norm) (hvi k) fun x => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (Δ η x)]
    exact mul_le_mul_of_nonneg_left (softNorm_sub_le ε _ _) (abs_nonneg _)
  refine le_of_tendsto_of_tendsto' hRight' hLeft fun k => ?_
  have hs : ContDiff ℝ ∞ (fun y => taggedSoftNorm ε (v (φ k) y)) :=
    (taggedSoftNorm_smooth hε).comp (hv.isTest (φ k)).smooth
  obtain ⟨hI, hpair⟩ := real_laplacian_pair_on isOpen_univ hs.contDiffOn hη (subset_univ _)
  rw [hpair]
  refine integral_mono ?_ hI fun x => ?_
  · exact (integrable_inner_of_memLp (hQ.memLp k) (hls.memLp k)).congr (.of_forall fun x => by
      simp only [q, real_inner_smul_left, div_eq_inv_mul])
  · rw [mul_comm (Δ (fun y => taggedSoftNorm ε (v (φ k) y)) x)]
    exact mul_le_mul_of_nonneg_left
      (taggedSoftNorm_laplacian_lower (hv.isTest (φ k)).smooth hε x) (hη0 x)

/-- The weak Kato inequality with the directional source taken as zero
where the tagged vector vanishes. -/
theorem taggedNorm_weak_Kato {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {η : R3 → ℝ} (hη : IsTest η) (hη0 : ∀ x, 0 ≤ η x) :
    (∫ x, η x * (⟪u x,l x⟫_ℝ / ‖u x‖)) ≤ ∫ x, Δ η x * ‖u x‖ := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hε1 (k : ℕ) : ε k ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hL := hu.memLp_laplacian
  have hme := hu.hasH1Gradient.memLp.aestronglyMeasurable
  have hmL := hL.aestronglyMeasurable
  have hSoft (x : R3) :
      Tendsto (fun k => taggedSoftNorm (ε k) (u x)) atTop (𝓝 ‖u x‖) := by
    have hc : Continuous fun e : ℝ => taggedSoftNorm e (u x) := by unfold taggedSoftNorm; fun_prop
    simpa [Function.comp_def, taggedSoftNorm, Real.sqrt_sq (norm_nonneg _)]
      using (hc.tendsto 0).comp hε0
  have hSoftMeas (k : ℕ) : AEStronglyMeasurable (fun x => taggedSoftNorm (ε k) (u x)) volume :=
    (taggedSoftNorm_smooth (hε k)).continuous.comp_aestronglyMeasurable hme
  have hLeft : Tendsto
      (fun k => ∫ x, Δ η x * taggedSoftNorm (ε k) (u x)) atTop
      (𝓝 (∫ x, Δ η x * ‖u x‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |Δ η x| * ‖u x‖ + |Δ η x|)
      (fun k => hη.laplacian.smooth.continuous.aestronglyMeasurable.mul (hSoftMeas k))
      ((L2Limit.integrable_smul hη.laplacian.memLp.abs hu.hasH1Gradient.memLp.norm).add
        (hη.laplacian.smooth.continuous.integrable_of_hasCompactSupport hη.laplacian.compact).abs)
      (fun k => .of_forall fun x => ?_)
      (.of_forall fun x => (hSoft x).const_mul _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (taggedSoftNorm_pos (hε k) (u x)).le]
    have h := softNorm_le_norm_add_abs (ε k) (u x)
    rw [abs_of_pos (hε k)] at h
    calc
      _ ≤ |Δ η x| * (‖u x‖ + ε k) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ |Δ η x| * (‖u x‖ + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (hε1 k) _) (abs_nonneg _)
      _ = _ := by rw [mul_add, mul_one]
  have hRight : Tendsto
      (fun k => ∫ x, η x * (⟪u x,l x⟫_ℝ / taggedSoftNorm (ε k) (u x))) atTop
      (𝓝 (∫ x, η x * (⟪u x,l x⟫_ℝ / ‖u x‖))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |η x| * ‖l x‖)
      (fun k => hη.smooth.continuous.aestronglyMeasurable.mul
        ((hme.inner hmL).div₀ (hSoftMeas k)))
      (L2Limit.integrable_smul hη.memLp.abs hL.norm)
      (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_div_softNorm_le _ _ _) (abs_nonneg _)
    · by_cases hx : u x = 0
      · simp [hx]
      · exact (tendsto_const_nhds.div (hSoft x) (norm_ne_zero_iff.2 hx)).const_mul _
  exact le_of_tendsto_of_tendsto' hRight hLeft fun k => regularized_Kato hu hη hη0 (hε k)

/-- The physical spectator form yields an inhomogeneous subsolution for the
length of the tagged vector error. No condition on its zero set is needed. -/
theorem taggedNorm_weak_subsolution {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {Ω : Set R3} {V S : R3 → ℝ}
    (hEq : ∀ᵐ x ∂volume, x ∈ Ω →
      2 * (V x * ‖u x‖ ^ 2 - S x * ‖u x‖) ≤ ⟪u x,l x⟫_ℝ)
    (hS : ∀ x ∈ Ω, 0 ≤ S x) {η : R3 → ℝ} (hη : IsTest η) (hη0 : ∀ x, 0 ≤ η x)
    (hsupp : tsupport η ⊆ Ω)
    (hI : Integrable fun x => η x * (2 * (V x * ‖u x‖ - S x))) :
    (∫ x, η x * (2 * (V x * ‖u x‖ - S x))) ≤ ∫ x, Δ η x * ‖u x‖ := by
  refine (integral_mono_ae hI ?_ ?_).trans (taggedNorm_weak_Kato hu hη hη0)
  · refine (L2Limit.integrable_smul hη.memLp.abs hu.memLp_laplacian.norm).mono'
      (hη.smooth.continuous.aestronglyMeasurable.mul
        ((hu.hasH1Gradient.memLp.aestronglyMeasurable.inner hu.memLp_laplacian.aestronglyMeasurable).div₀
          hu.hasH1Gradient.memLp.aestronglyMeasurable.norm)) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_norm]
    calc
      _ ≤ (‖u x‖ * ‖l x‖) / ‖u x‖ :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ _ := div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (le_of_eq (mul_comm _ _))
  · filter_upwards [hEq] with x hx
    by_cases h0 : η x = 0
    · simp [h0]
    have hxΩ := hsupp (subset_tsupport _ h0)
    refine mul_le_mul_of_nonneg_left ?_ (hη0 x)
    by_cases hz : u x = 0
    · simpa [hz] using hS x hxΩ
    · apply (le_div_iff₀ (norm_pos_iff.mpr hz)).2
      calc
        _ = 2 * (V x * ‖u x‖ ^ 2 - S x * ‖u x‖) := by ring
        _ ≤ _ := hx hxΩ

end MolecularGround.Fractional.ReciprocalCrossing
