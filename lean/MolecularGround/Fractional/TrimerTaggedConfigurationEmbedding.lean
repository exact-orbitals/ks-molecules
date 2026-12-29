module

public import MolecularGround.Fractional.TrimerTaggedVectorConfigurationBound
public import MolecularGround.Fractional.TrimerTaggedSmoothFiber
public import MolecularGround.Fractional.TrimerNeutralDensityFloor

/-! Global configuration (H^2) gives continuous marked (L^2) fibers. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Classical in
/-- Unscaled tagged fiber of a measurable configuration wave. -/
def configurationTaggedFiber {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (j : Fin (n + 1)) (v : Config (n + 1) → H) (x : R3) :
    Lp H 2 (volume : Measure (Config n)) :=
  if h : MemLp (fun z => v (putAt j x z)) 2 volume then h.toLp _ else 0

theorem exists_taggedSliceLimit {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (j : Fin (n + 1)) {v : ℕ → Config (n + 1) → H}
    {f : Config (n + 1) → H} (h : L2Limit Set.univ v f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, Tendsto
      (fun k => configurationTaggedFiber j (v (φ k)) x) atTop
      (𝓝 (configurationTaggedFiber j f x)) := by
  let e := oneLeaves j
  let a := fun k x => ∫ z, ‖v k (e.join x z) - f (e.join x z)‖ ^ 2
  have hA (k : ℕ) := e.integral_join (((h.memLp k).sub h.memLp_limit).integrable_norm_pow two_ne_zero)
  have hI (k : ℕ) : Integrable (a k) := (hA k).2.1
  have hT : Tendsto (fun k => ∫ x, a k x) atTop (𝓝 0) :=
    h.tendsto_integral_sq_sub.congr fun k => (hA k).2.2.symm
  have hM : TendstoInMeasure volume a atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have hN (k : ℕ) : eLpNorm (a k - 0) 1 volume = ENNReal.ofReal (∫ x, a k x) := by
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hI k).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hI k)]
      have hnn (x : Config 1) : 0 ≤ a k x := integral_nonneg fun _ => sq_nonneg _
      simp only [Real.norm_of_nonneg (hnn _)]
    simp only [hN]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hT
  obtain ⟨φ, hφ, hAE⟩ := hM.exists_seq_tendsto_ae
  have h0 := measurePreserving_oneAt.quasiMeasurePreserving.ae hAE
  have h1 := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.memLp_join h.memLp_limit)
  have h2 := ae_all_iff.2 fun k =>
    measurePreserving_oneAt.quasiMeasurePreserving.ae (e.memLp_join (h.memLp (φ k)))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h0, h1, h2] with x hx hfx hvx
  have hSl : L2Limit Set.univ (fun k z => v (φ k) (putAt j x z))
      (fun z => f (putAt j x z)) := L2Limit.of_integral_sq_sub hvx hfx hx
  have hT' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hvx _ hfx).2 hSl.tendsto
  change MemLp (fun z => f (putAt j x z)) 2 volume at hfx
  change ∀ k, MemLp (fun z => v (φ k) (putAt j x z)) 2 volume at hvx
  have he₀ : configurationTaggedFiber j f x = hfx.toLp _ := by
    simp only [configurationTaggedFiber, dite_eq_left hfx]
  have he₁ : (fun k => configurationTaggedFiber j (v (φ k)) x) =
      fun k => (hvx k).toLp _ := funext fun k => by
        simp only [configurationTaggedFiber, dite_eq_left (hvx k)]
  rw [he₀, he₁]
  exact hT'

private theorem smoothTaggedFiber_sub {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Fin (n + 1))
    {u v : Config (n + 1) → H} (hu : IsTest u) (hv : IsTest v)
    (hsub : IsTest (u - v)) (x : R3) :
    smoothTaggedFiber j hu x - smoothTaggedFiber j hv x = smoothTaggedFiber j hsub x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (smoothTaggedFiber j hu x) (smoothTaggedFiber j hv x),
    smoothTaggedFiber_coe j hu x, smoothTaggedFiber_coe j hv x,
    smoothTaggedFiber_coe j hsub x] with z h hu' hv' hs
  simp only [h, Pi.sub_apply, hu', hv', hs]

/-- Continuous marked configuration fibers, uniformly bounded by the
whole-configuration (H^2) graph norm. -/
theorem exists_configurationTaggedFiber_continuous :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {ι : Type*} [Fintype ι] (j : Fin (n + 1))
      {f l : Config (n + 1) → EuclideanSpace ℂ ι}
      {g : Fin (n + 1) × Fin 3 → Config (n + 1) → EuclideanSpace ℂ ι},
      HasH2Laplacian f g l →
      ∃ F : R3 → Lp (EuclideanSpace ℂ ι) 2 (volume : Measure (Config n)),
        Continuous F ∧ F =ᵐ[volume] configurationTaggedFiber j f ∧
        ∀ x, ‖F x‖ ≤ C * ((eLpNorm f 2 volume).toReal + (eLpNorm l 2 volume).toReal) := by
  obtain ⟨K, hK, hKBound⟩ := exists_tagged_vector_configuration_bound
  let C := Real.sqrt (3 * K)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC₂ : C ^ 2 = 3 * K := Real.sq_sqrt (by positivity)
  refine ⟨C, hC, fun {n ι} _ j {f l g} hf => ?_⟩
  have hBound {w : Config (n + 1) → EuclideanSpace ℂ ι} (hw : IsTest w) (x : R3) :
      ‖smoothTaggedFiber j hw x‖ ≤ C *
        ((eLpNorm w 2 volume).toReal + (eLpNorm (Δ w) 2 volume).toReal) := by
    have h := hKBound j hw x
    have hz := taggedVectorLaplacian_sq_le j hw
    change ‖(taggedMemLp_test j hw x).toLp _‖ ≤ _
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (by positivity : 0 ≤ C * ((eLpNorm w 2 volume).toReal + (eLpNorm (Δ w) 2 volume).toReal))
    rw [Lp.norm_toLp, toReal_eLpNorm_sq (taggedMemLp_test j hw x), mul_pow, hC₂]
    have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hz _) hK)
    rw [← toReal_eLpNorm_sq hw.memLp, ← toReal_eLpNorm_sq hw.laplacian.memLp] at h'
    nlinarith only [h', mul_nonneg hK (sq_nonneg (eLpNorm w 2 volume).toReal),
      mul_nonneg hK (mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm w 2 volume))
        (ENNReal.toReal_nonneg (a := eLpNorm (Δ w) 2 volume)))]
  obtain ⟨v, M, ht, he⟩ := hf.exists_testLimit
  have h0 := ht.limit
  have h1 := ht.laplacian
  let a := fun k => (h0.memLp k).toLp (v k)
  let b := fun k => (h1.memLp k).toLp (Δ (v k))
  have ha : Tendsto a atTop (𝓝 (h0.memLp_limit.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h0.memLp _ h0.memLp_limit).2 h0.tendsto
  have hb : Tendsto b atTop (𝓝 (h1.memLp_limit.toLp _)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h1.memLp _ h1.memLp_limit).2 h1.tendsto
  let V := fun k => BoundedContinuousFunction.ofNormedAddCommGroup (smoothTaggedFiber j (ht.isTest k))
    (smoothTaggedFiber_continuous j (ht.isTest k)) _ (hBound (ht.isTest k))
  have hd (j₁ k : ℕ) : dist (V j₁) (V k) ≤ C * (dist (a j₁) (a k) + dist (b j₁) (b k)) := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    let hv : IsTest (v j₁ - v k) :=
      ⟨(ht.isTest j₁).smooth.sub (ht.isTest k).smooth, (ht.isTest j₁).compact.sub (ht.isTest k).compact⟩
    have h := hBound hv x
    have hΔ : Δ (v j₁ - v k) = Δ (v j₁) - Δ (v k) := funext fun y =>
      ((ht.isTest j₁).smooth.contDiffAt.of_le (by simp)).laplacian_sub
        ((ht.isTest k).smooth.contDiffAt.of_le (by simp))
    rw [hΔ] at h
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp,
      Lp.norm_toLp]
    change ‖smoothTaggedFiber j (ht.isTest j₁) x - smoothTaggedFiber j (ht.isTest k) x‖ ≤ _
    rwa [smoothTaggedFiber_sub j (ht.isTest j₁) (ht.isTest k) hv]
  have hV : CauchySeq V := by
    have h := ha.cauchySeq.prodMk hb.cauchySeq
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h (ε / (2 * C + 1)) (by positivity)
    refine ⟨N, fun j₁ hj₁ k hk => (hd j₁ k).trans_lt ?_⟩
    have h2 := (lt_div_iff₀ (by positivity)).1 (hN j₁ hj₁ k hk)
    rw [Prod.dist_eq] at h2
    have h3 := le_max_left (dist (a j₁) (a k)) (dist (b j₁) (b k))
    have h4 := le_max_right (dist (a j₁) (a k)) (dist (b j₁) (b k))
    have h5 := dist_nonneg (x := a j₁) (y := a k)
    simp only at h2
    nlinarith
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hV
  have hu : TendstoUniformly (fun k => smoothTaggedFiber j (ht.isTest k)) F atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hF
  obtain ⟨φ, hφ, hAE⟩ := exists_taggedSliceLimit j h0
  refine ⟨F, F.continuous, ?_, fun x => ?_⟩
  · filter_upwards [hAE] with x hx
    have hn := (hu.tendsto_at x).comp hφ.tendsto_atTop
    have hEqual (k : ℕ) : smoothTaggedFiber j (ht.isTest k) x = configurationTaggedFiber j (v k) x := by
      rw [configurationTaggedFiber, dite_eq_left (taggedMemLp_test j (ht.isTest k) x)]
      rfl
    exact tendsto_nhds_unique (hn.congr' (.of_forall fun k => hEqual (φ k))) hx
  · have h := (ha.norm.add hb.norm).const_mul C
    simp only [a, b, Lp.norm_toLp, ← eLpNorm_congr_ae he] at h
    exact le_of_tendsto_of_tendsto (hu.tendsto_at x).norm h
      (.of_forall fun k => hBound (ht.isTest k) x)

end MolecularGround.Fractional.ReciprocalCrossing
