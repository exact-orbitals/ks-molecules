module

public import MolecularGround.Analysis.LeadingBound
public import MolecularGround.Proofs.EscapeAmplitude
public import MolecularGround.Proofs.FullEscape

/-!
# No complete escape

If all electrons of a localized eigenvector left together, then its leading term would be zero on no
open cone of directions (`IsEscape.exists_amplitude`). But in the directions in which electron `j`
moves slowly the continuation in the scale of the other electrons makes the eigenvector smaller
than its leading term (`IsFastContinuation.exists_average_tendsto`). So this does not happen
(`noCompleteEscape`).
-/

open MeasureTheory Set Topology Metric Filter
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {ρ : ℝ}

/-- Near a configuration the distances of the electrons other than `j` are bounded from below. -/
lemma exists_separated_ball (h1 : ∀ i, i ≠ j → pos X₀ i ≠ 0)
    (h2 : ∀ i, i ≠ j → ∀ k, k ≠ j → k ≠ i → pos X₀ i ≠ pos X₀ k) :
    ∃ c > 0, ∃ ρ > 0, 3 * ρ ≤ 1 / 20 ∧ ∀ y ∈ closedBall X₀ (3 * ρ), ∀ i, i ≠ j →
      c < ‖pos y i‖ ∧ ∀ k, k ≠ j → k ≠ i → c < ‖pos y i - pos y k‖ := by
  have h3 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, i ≠ j → c < ‖pos X₀ i‖ ∧
      ∀ k, k ≠ j → k ≠ i → c < ‖pos X₀ i - pos X₀ k‖ := by
    have h4 : ∀ r : ℝ, 0 < r → ∀ᶠ c in 𝓝[>] (0 : ℝ), c < r := fun r hr =>
      nhdsWithin_le_nhds (eventually_lt_nhds hr)
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = j
    · exact Eventually.of_forall fun c hc => absurd hi hc
    refine ((h4 _ (norm_pos_iff.2 (h1 i hi))).and (eventually_all.2 fun k => ?_)).mono
      fun c hc _ => hc
    by_cases hk : k ≠ j ∧ k ≠ i
    · exact (h4 _ (norm_pos_iff.2 (sub_ne_zero.2 (h2 i hi k hk.1 hk.2)))).mono fun c hc _ _ => hc
    · exact Eventually.of_forall fun c hk1 hk2 => absurd ⟨hk1, hk2⟩ hk
  obtain ⟨c, hc, hc0⟩ := (h3.and self_mem_nhdsWithin).exists
  have h5 : ∀ᶠ y in 𝓝 X₀, ∀ i, i ≠ j → c < ‖pos y i‖ ∧
      ∀ k, k ≠ j → k ≠ i → c < ‖pos y i - pos y k‖ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = j
    · exact Eventually.of_forall fun c hc => absurd hi hc
    refine (((continuous_pos i).norm.continuousAt.eventually_const_lt (hc i hi).1).and
      (eventually_all.2 fun k => ?_)).mono fun y hy _ => hy
    by_cases hk : k ≠ j ∧ k ≠ i
    · exact ((((continuous_pos i).sub (continuous_pos k)).norm.continuousAt.eventually_const_lt
        ((hc i hi).2 k hk.1 hk.2))).mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y hk1 hk2 => absurd ⟨hk1, hk2⟩ hk
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
  refine ⟨c, hc0, min (ε / 6) (1 / 60), by positivity, ?_, fun y hy => h6 y ?_⟩
  · linarith [min_le_right (ε / 6) (1 / 60 : ℝ)]
  · rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith [min_le_left (ε / 6) (1 / 60 : ℝ)]

/-- The patch has inner points. -/
lemma mem_interior_conePatch (hX : ‖others j X₀‖ = 1) (hρ : 0 < ρ) :
    (5 / 4 : ℝ) • X₀ ∈ interior (conePatch j X₀ ρ) := by
  have h0 : ‖others j ((5 / 4 : ℝ) • X₀)‖ = 5 / 4 := by
    rw [others_smul, norm_smul, hX, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hc : Continuous fun y : Config n => ‖others j y‖ := continuous_others.norm
  have h1 : ∀ᶠ y in 𝓝 ((5 / 4 : ℝ) • X₀), 1 < ‖others j y‖ ∧ ‖others j y‖ < 3 / 2 :=
    (hc.continuousAt.eventually_const_lt (by beta_reduce; rw [h0]; norm_num)).and
      (hc.continuousAt.eventually_lt_const (by beta_reduce; rw [h0]; norm_num))
  have h2 : ContinuousAt (fun y : Config n => ‖others j y‖⁻¹ • y) ((5 / 4 : ℝ) • X₀) :=
    (hc.continuousAt.inv₀ (by rw [h0]; norm_num)).smul continuousAt_id
  have h3 : ‖others j ((5 / 4 : ℝ) • X₀)‖⁻¹ • ((5 / 4 : ℝ) • X₀) = X₀ := by
    rw [h0, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have h4 := h2.eventually_mem (closedBall_mem_nhds (‖others j ((5 / 4 : ℝ) • X₀)‖⁻¹ •
    ((5 / 4 : ℝ) • X₀)) hρ)
  rw [h3] at h4
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h1, h4] with y hy1 hy2
  have hr : 0 < ‖others j y‖ := by linarith [hy1.1]
  refine ⟨(‖others j y‖, ‖others j y‖⁻¹ • y), ⟨⟨hy1.1.le, hy1.2.le⟩, ?_, hy2⟩, ?_⟩
  · change ‖others j (‖others j y‖⁻¹ • y)‖ = 1
    rw [others_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · change ‖others j y‖ • ‖others j y‖⁻¹ • y = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- The cone over an open set of separated configurations. -/
lemma isDirectionCone_coneOver {W : Set (Config n)} (hW : IsOpen W) (hne : W.Nonempty)
    (hs : ∀ Y ∈ W, IsSeparated Y) : IsDirectionCone (coneOver W) where
  isOpen := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨t, ht, Y, hY, rfl⟩
    have h1 : ContinuousAt (fun Z : Config n => t⁻¹ • Z) (t • Y) := by fun_prop
    have h2 : t⁻¹ • t • Y = Y := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    filter_upwards [h1.eventually_mem (hW.mem_nhds (h2.symm ▸ hY))] with Z hZ
    exact ⟨t, ht, _, hZ, by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  nonempty := hne.imp fun Y hY => ⟨1, one_pos, Y, hY, (one_smul ℝ Y).symm⟩
  smul_mem := by
    rintro s hs _ ⟨t, ht, Y, hY, rfl⟩
    exact ⟨s * t, mul_pos hs ht, Y, hY, smul_smul s t Y⟩
  separated := by
    rintro _ ⟨t, ht, Y, hY, rfl⟩
    exact (isDirectionCone_isSeparated ⟨Y, hs Y hY⟩).smul_mem t ht Y (hs Y hY)

/-- A continuous function on an open set is zero if all averages against test functions are. -/
lemma eq_zero_of_averages {ι : Type*} [Fintype ι] {W : Set (EuclideanSpace ℝ ι)} (hW : IsOpen W)
    {f : EuclideanSpace ℝ ι → ℂ} (hf : ContinuousOn f W)
    (h : ∀ a : EuclideanSpace ℝ ι → ℝ, IsTest a → tsupport a ⊆ W → ∫ x, a x • f x = 0) :
    ∀ x ∈ W, f x = 0 := by
  have h1 := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hf.locallyIntegrableOn hW.measurableSet) fun a ha hc hs => h a ⟨ha, hc⟩ hs
  have h2 : f =ᵐ[volume.restrict W] fun _ => 0 := (ae_restrict_iff' hW.measurableSet).2 h1
  exact fun x hx => Measure.eqOn_open_of_ae_eq h2 hW hf continuousOn_const hx

/-- **No complete escape.** From a localized eigenvector of at least two electrons never all
electrons leave together. -/
theorem noCompleteEscape (continuation : FastContinuation) : NoCompleteEscape := by
  intro mol hmol n m E D Ψ e 𝒞 hn h he
  have identity := weightedIdentity
  have ion := ionAtInfinity (stayingEstimate identity) (slowVariation identity) localCompactness
  have hD := he.rate_pos
  have hE : E = -(1 / 2) * D ^ 2 := by
    rw [scalar_vacuum_energy ion h he]
    ring
  have he' := he.allLeave identity (by omega) h
  obtain ⟨A, hAs, hAh, hAl, hAn⟩ := he'.exists_amplitude h
  have hZ : 0 < mol.totalCharge :=
    Finset.sum_pos (fun a _ => mol.charge_pos a) ⟨⟨0, hmol⟩, Finset.mem_univ _⟩
  -- a direction in which electron `j` and the others are at the same distance
  let j : Fin n := ⟨0, by omega⟩
  let i₀ : Fin n := ⟨1, by omega⟩
  obtain ⟨X, hX1, hX2⟩ := he'.cone.nonempty
  have hi₀ : i₀ ≠ j := by simp [i₀, j]
  have hr : 0 < ‖others j X‖ := by
    refine norm_pos_iff.2 fun h1 => hX1 i₀ ?_
    rw [← pos_others_of_ne hi₀, h1]
    rfl
  have hs : 0 < ‖pos X j‖ := norm_pos_iff.2 (hX1 j)
  set X₀ := rescale j ‖others j X‖⁻¹ ‖pos X j‖⁻¹ X with hX₀
  have hX₀r : ‖others j X₀‖ = 1 := by
    rw [hX₀, others_rescale, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hX₀s : ‖pos X₀ j‖ = 1 := by
    rw [hX₀, pos_rescale_self, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
  obtain ⟨c, hc, ρ, hρ, hρ1, hsep⟩ := exists_separated_ball (j := j) (X₀ := X₀)
    (fun i hi => by
      rw [hX₀, pos_rescale_of_ne hi]
      exact smul_ne_zero (inv_ne_zero hr.ne') (hX1 i))
    (fun i hi k hk hki => by
      rw [hX₀, pos_rescale_of_ne hi, pos_rescale_of_ne hk]
      exact fun h1 => hX2 hki.symm (smul_right_injective _ (inv_ne_zero hr.ne') h1))
  have hP : IsPatch j c (conePatch j X₀ (3 * ρ)) :=
    isPatch_conePatch hX₀s hρ1 fun y hy _ => hsep y hy
  have hP' : IsPatch j c (conePatch j X₀ ρ) := isPatch_conePatch hX₀s (by linarith) fun y hy _ =>
    hsep y (closedBall_subset_closedBall (by linarith) hy)
  obtain ⟨C, hC, hcont⟩ := continuation mol hmol n E D Ψ hn h hD hE he.rate_below j c hc
  choose u hu using hcont
  choose X₂ hX₂ using fun σ => (hu σ).exists_average_tendsto hC hD hZ hc hρ hX₀s hρ1 hP hP'
  -- one scale for all spins
  obtain ⟨x₁, hx₁⟩ := (Set.finite_range X₂).bddAbove
  set x := max x₁ (max 2 (4 / c)) with hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hx3 : 4 / c ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have hx0 : x ≠ 0 := by linarith
  set W := interior (stretch j x '' conePatch j X₀ ρ) with hW
  have hWsep : ∀ Y ∈ W, IsSeparated Y := fun Y hY => by
    obtain ⟨y, hy, rfl⟩ := interior_subset hY
    obtain ⟨-, -, -, h4, h5⟩ := hP'.stretch_distances hc hx2 hx3 hy
    exact ⟨h4, fun i k hik => dist_pos.1 (lt_of_lt_of_le (by positivity) (h5 i k hik))⟩
  have hWne : stretch j x ((5 / 4 : ℝ) • X₀) ∈ W := by
    have h1 : stretch j x = rescaleHomeo j hx0 one_ne_zero := funext fun y => stretch_eq x y
    rw [hW, h1, ← Homeomorph.image_interior]
    exact mem_image_of_mem _ (mem_interior_conePatch hX₀r hρ)
  have hzero : ∀ σ, ∀ Y ∈ W, A σ Y = 0 := fun σ => by
    refine eq_zero_of_averages isOpen_interior ((hAs σ).continuousOn.mono hWsep) fun a ha haW => ?_
    refine tendsto_nhds_unique (hAl σ a ha (haW.trans hWsep)) ?_
    simp only [join_allLeave]
    exact hX₂ σ x ((hx₁ (mem_range_self σ)).trans (le_max_left _ _)) a ha
      (haW.trans interior_subset)
  have hcone := isDirectionCone_coneOver isOpen_interior ⟨_, hWne⟩ hWsep
  obtain ⟨σ, Z, ⟨t, ht, Y, hY, rfl⟩, hZ1⟩ := hAn (coneOver W) hcone.separated hcone
  exact hZ1 ((hAh σ t ht Y (hWsep Y hY)).trans (hzero σ Y hY))

end MolecularGround
