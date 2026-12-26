module

public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.HardyBounded
public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Statements.Density

/-!
# Representatives of functions that are locally in `H¹`

A function whose weak gradient is bounded on compact sets agrees almost everywhere with a continuous
function (`IsLocalH1.exists_continuous`). On an open set where a function is smooth, its weak
gradient is the classical one (`HasWeakGradientOn.ae_eq_partialDeriv`), and the same holds for its
weak Laplacian (`IsWeakLaplacian.ae_eq_sum_partialDeriv`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public section

namespace MolecularGround

/-- Continuous functions on the balls that agree with `f` almost everywhere fit together. -/
lemma exists_continuous_of_balls {f : R3 → ℝ}
    (h : ∀ n : ℕ, ∃ F : R3 → ℝ, Continuous F ∧ ∀ᵐ x, x ∈ ball (0 : R3) n → F x = f x) :
    ∃ F : R3 → ℝ, Continuous F ∧ F =ᵐ[volume] f := by
  choose G hG hGf using h
  have h1 : ∀ m n : ℕ, m ≤ n → Set.EqOn (G m) (G n) (ball 0 m) := fun m n hmn =>
    Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_ball).2 (by
      filter_upwards [hGf m, hGf n] with x h1 h2 hx
      rw [h1 hx, h2 (ball_subset_ball (Nat.cast_le.2 hmn) hx)])) isOpen_ball (hG m).continuousOn
      (hG n).continuousOn
  let k : R3 → ℕ := fun x => ⌊‖x‖⌋₊ + 1
  have hk : ∀ x, x ∈ ball (0 : R3) (k x) := fun x => by
    simpa [k] using Nat.lt_floor_add_one ‖x‖
  have h2 : ∀ n : ℕ, ∀ x ∈ ball (0 : R3) n, G (k x) x = G n x := fun n x hx => by
    refine h1 _ _ ?_ (hk x)
    have h3 : ‖x‖ < n := by simpa using hx
    exact Nat.succ_le_of_lt ((Nat.floor_lt (norm_nonneg _)).2 h3)
  refine ⟨fun x => G (k x) x, continuous_iff_continuousAt.2 fun x => ?_, ?_⟩
  · refine ((hG (k x)).continuousAt).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (hk x)] with y hy
    exact (h2 _ y hy).symm
  · filter_upwards [ae_all_iff.2 hGf] with x hx
    exact hx _ (hk x)

/-- **A continuous representative.** -/
theorem IsLocalH1.exists_continuous {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (h : IsLocalH1 Set.univ f g) (hg : ∀ i, LocallyMemLp Set.univ (g i) ∞) :
    ∃ F : R3 → ℝ, Continuous F ∧ F =ᵐ[volume] f := by
  refine exists_continuous_of_balls fun n => ?_
  obtain ⟨ζ, z1, -, z2, V, z3, z4, z5⟩ := exists_cutoff_eq_one isOpen_univ
    (isCompact_closedBall (0 : R3) n) (Set.subset_univ _)
  have hc := z1.compact.isCompact
  obtain ⟨F, K, hF, hFL⟩ := (h.weak.hasH1Gradient_smul h.memLp_two h.gradient z1
      (Set.subset_univ _)).exists_lipschitz fun i => by
    refine (exists_norm_le_of_memLp_top (f := fun x => ζ x • g i x + partialDeriv i ζ x • f x)
      (LocallyMemLp.memLp_of_eq_zero (K := tsupport ζ) ?_ hc
      (ae_of_all _ fun x hx => ?_))).imp fun _ hC => hC.2.mono fun x hx => by
        rwa [Real.norm_eq_abs] at hx
    · have h4 : ∀ {k : R3 → ℝ}, IsTest k → LocallyMemLp Set.univ k ∞ := fun hk =>
        .of_continuousOn hk.smooth.continuous.continuousOn
      exact ((h4 z1).mul (hg i)).add ((h4 (z1.partialDeriv i)).mul h.bounded)
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport fun h =>
        hx (tsupport_partialDeriv ζ i h), zero_smul, zero_smul, add_zero]
  refine ⟨F, hFL.continuous, ?_⟩
  filter_upwards [hF] with x hx hxn
  rw [hx, z5 x (z4 (ball_subset_closedBall hxn)), one_smul]

/-- A function in the local space `L^∞` is bounded on compact sets. -/
lemma LocallyMemLp.isLocallyBounded {f : R3 → ℝ} (h : LocallyMemLp Set.univ f ∞) :
    IsLocallyBounded f := fun K hK => by
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_memLp_top ((memLp_indicator_iff_restrict
    hK.measurableSet.nullMeasurableSet).2 (h K (Set.subset_univ K) hK))
  exact ⟨C, hC.mono fun x hx hx' => by rwa [Set.indicator_of_mem hx'] at hx⟩

/-- Two continuous functions with `f ≤ g` almost everywhere on an open set satisfy `f ≤ g` there. -/
lemma le_of_ae_le_of_isOpen {f g : R3 → ℝ} {V : Set R3} (hV : IsOpen V) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ᵐ x, x ∈ V → f x ≤ g x) : ∀ x ∈ V, f x ≤ g x := fun _ hx =>
  min_eq_left_iff.1 (Measure.eqOn_open_of_ae_eq (μ := volume)
    ((ae_restrict_iff' hV.measurableSet).2 (h.mono fun _ hy hy' => min_eq_left (hy hy')))
    hV (hf.min hg).continuousOn hf.continuousOn hx)

section Smooth

variable {Ω : Set R3} {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}

/-- The classical gradient is a weak gradient. -/
lemma hasWeakGradientOn_of_contDiffOn (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    HasWeakGradientOn Ω f fun i => partialDeriv i f := by
  intro η hη hs i
  obtain ⟨ζ, z1, z2, -, V, z3, z4, z5⟩ := exists_cutoff_eq_one hΩ hη.compact.isCompact hs
  have h1 : ContDiff ℝ ∞ fun x => ζ x * f x := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport ζ
    · exact z1.smooth.contDiffAt.mul (hf.contDiffAt (hΩ.mem_nhds (z2 hx)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have h2 := hasWeakGradient_of_contDiff h1 η hη i
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h2.trans (congrArg _
    (integral_congr_ae (ae_of_all _ fun x => ?_))))
  · by_cases hx : partialDeriv i η x = 0
    · simp [hx]
    · simp [z5 x (z4 (tsupport_partialDeriv η i (subset_tsupport _ hx)))]
  · by_cases hx : η x = 0
    · simp [hx]
    · have h3 : (fun y => ζ y * f y) =ᶠ[𝓝 x] f := by
        filter_upwards [z3.mem_nhds (z4 (subset_tsupport _ hx))] with y hy
        rw [z5 y hy, one_mul]
      simp only [partialDeriv, h3.fderiv_eq]

lemma LocallyMemLp.locallyIntegrableOn (hΩ : IsOpen Ω) (h : LocallyMemLp Ω f 1) :
    LocallyIntegrableOn f Ω volume :=
  (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hK hc =>
    memLp_one_iff_integrable.1 (h K hK hc)

/-- **The weak gradient of a smooth function.** -/
lemma HasWeakGradientOn.ae_eq_partialDeriv (hΩ : IsOpen Ω) (h : HasWeakGradientOn Ω f g)
    (hg : ∀ i, LocallyMemLp Ω (g i) 1) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin 3) :
    ∀ᵐ x, x ∈ Ω → g i x = partialDeriv i f x := by
  have h1 : LocallyMemLp Ω (partialDeriv i f) 1 :=
    .of_continuousOn (contDiffOn_partialDeriv hΩ hf i).continuousOn
  have h2 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((hg i).sub h1).locallyIntegrableOn hΩ) fun η e1 e2 e3 => by
      have hη : IsTest η := ⟨e1, e2⟩
      simp only [smul_sub]
      rw [integral_sub ((hg i).integrable_smul le_rfl e1.continuous e2 e3)
        (h1.integrable_smul le_rfl e1.continuous e2 e3), sub_eq_zero, ← neg_inj,
        ← h η hη e3 i, hasWeakGradientOn_of_contDiffOn hΩ hf η hη e3 i]
  exact h2.mono fun x hx hx' => sub_eq_zero.1 (hx hx')

/-- **The weak Laplacian of a smooth function.** -/
lemma IsWeakLaplacian.ae_eq_sum_partialDeriv (hΩ : IsOpen Ω) {l : R3 → ℝ} (h : IsWeakLaplacian f l)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ∀ᵐ x, x ∈ Ω → l x = ∑ i, partialDeriv i (partialDeriv i f) x := by
  have h1 := fun i => contDiffOn_partialDeriv hΩ hf i
  have h2 : ∀ i, LocallyMemLp Ω (partialDeriv i (partialDeriv i f)) 1 := fun i =>
    .of_continuousOn (contDiffOn_partialDeriv hΩ (h1 i) i).continuousOn
  have h3 : LocallyMemLp Ω l 1 := .of_locallyIntegrable h.locallyIntegrable
  have h4 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h3.sub (.sum fun i (_ : i ∈ Finset.univ) => h2 i)).locallyIntegrableOn hΩ)
    fun η e1 e2 e3 => by
      have hη : IsTest η := ⟨e1, e2⟩
      have i1 := fun i => (h2 i).integrable_smul le_rfl e1.continuous e2 e3
      have e4 : ∀ i, ∫ x, partialDeriv i (partialDeriv i η) x * f x =
          ∫ x, η x * partialDeriv i (partialDeriv i f) x := fun i => by
        have t1 := hasWeakGradientOn_of_contDiffOn hΩ hf _ (hη.partialDeriv i)
          ((tsupport_partialDeriv η i).trans e3) i
        have t2 := hasWeakGradientOn_of_contDiffOn hΩ (h1 i) η hη e3 i
        simp only [smul_eq_mul] at t1 t2
        rw [t1, t2, neg_neg]
      have i2 : ∀ i, Integrable fun x => partialDeriv i (partialDeriv i η) x * f x := fun i =>
        (LocallyMemLp.of_continuousOn (p := 1) hf.continuousOn).integrable_smul le_rfl
          ((hη.partialDeriv i).partialDeriv i).smooth.continuous
          ((hη.partialDeriv i).partialDeriv i).compact
          (((tsupport_partialDeriv _ i).trans (tsupport_partialDeriv η i)).trans e3)
      have e5 := h.weak η hη
      simp only [mul_comm (f _), mul_comm (l _), laplacian_eq_sum_partialDeriv e1,
        Finset.sum_mul] at e5
      rw [integral_finsetSum _ fun i _ => i2 i, Finset.sum_congr rfl fun i _ => e4 i] at e5
      have i3 := h3.integrable_smul le_rfl e1.continuous e2 e3
      simp only [smul_eq_mul, mul_sub, Finset.mul_sum] at i1 i3 ⊢
      rw [integral_sub i3 (integrable_finsetSum _ fun i _ => i1 i),
        integral_finsetSum _ fun i _ => i1 i, e5, sub_self]
  exact h4.mono fun x hx hx' => sub_eq_zero.1 (hx hx')

end Smooth

end MolecularGround
