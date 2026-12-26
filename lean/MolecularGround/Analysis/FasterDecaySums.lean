module

public import MolecularGround.Analysis.ConeMoments

/-!
# Sums and products of functions that decay faster

Functions that decay faster than `e^{-D|X|}` over a cone form a vector space, and the factors of the
sources of a system on a cone act on it (`HasFasterDecay.sourceFactor`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {e : Division n m q} {D : ℝ} {u v : Config n → ℂ} {𝒞 𝒰 : Set (Config m)}

/-- The cone over a compact set of nonzero points is measurable. -/
lemma measurableSet_coneOver {K : Set (Config m)} (hK : IsCompact K) (h0 : ∀ X ∈ K, X ≠ 0) :
    MeasurableSet (coneOver K) := by
  have h1 : IsCompact ((fun X : Config m => ‖X‖⁻¹ • X) '' K) :=
    hK.image_of_continuousOn ((continuous_norm.continuousOn.inv₀ fun X hX =>
      norm_ne_zero_iff.2 (h0 X hX)).smul continuousOn_id)
  have h2 : coneOver K = {X | X ≠ 0} ∩ (fun X : Config m => ‖X‖⁻¹ • X) ⁻¹'
      ((fun X : Config m => ‖X‖⁻¹ • X) '' K) := by
    have key : ∀ (t : ℝ) (Y : Config m), 0 < t → ‖t • Y‖⁻¹ • t • Y = ‖Y‖⁻¹ • Y := fun t Y ht => by
      rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ ht.ne', one_mul]
    ext X
    constructor
    · rintro ⟨t, ht, Y, hY, rfl⟩
      exact ⟨smul_ne_zero ht.ne' (h0 Y hY), Y, hY, (key t Y ht).symm⟩
    · rintro ⟨hX, Y, hY, h3⟩
      have hX' := norm_pos_iff.2 hX
      have hY' := norm_pos_iff.2 (h0 Y hY)
      refine ⟨‖X‖ * ‖Y‖⁻¹, by positivity, Y, hY, ?_⟩
      simp only at h3
      rw [mul_smul, h3, smul_smul, mul_inv_cancel₀ hX'.ne', one_smul]
  rw [h2]
  exact isOpen_ne.measurableSet.inter
    ((measurable_norm.inv.smul measurable_id) h1.isClosed.measurableSet)

/-- A smaller gain. -/
lemma memLp_gain_mono {c c' : ℝ} (hc : c ≤ c') {μ : Measure (Config n)}
    (h : MemLp (fun x => Real.exp ((D + c') * ‖e.leaving x‖ + c' * ‖e.staying x‖) • u x) 2 μ) :
    MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2 μ := by
  have h1 : (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) =
      fun x => Real.exp (-((c' - c) * (‖e.leaving x‖ + ‖e.staying x‖))) •
        (Real.exp ((D + c') * ‖e.leaving x‖ + c' * ‖e.staying x‖) • u x) := by
    funext x
    rw [smul_smul, ← Real.exp_add]
    ring_nf
  have hcont : Continuous fun x : Config n =>
      Real.exp (-((c' - c) * (‖e.leaving x‖ + ‖e.staying x‖))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (e.continuous_leaving.norm.add e.continuous_staying.norm)).neg
  rw [h1]
  refine h.of_le (hcont.aestronglyMeasurable.smul h.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
  exact mul_nonneg (sub_nonneg.2 hc) (by positivity)

namespace HasFasterDecay

lemma zero : HasFasterDecay e D 𝒰 fun _ => 0 := fun K _ _ => ⟨1, one_pos, by simp⟩

lemma add (hu : HasFasterDecay e D 𝒰 u) (hv : HasFasterDecay e D 𝒰 v) :
    HasFasterDecay e D 𝒰 fun x => u x + v x := fun K hK𝒰 hK => by
  obtain ⟨c, hc, h1⟩ := hu K hK𝒰 hK
  obtain ⟨c', hc', h2⟩ := hv K hK𝒰 hK
  refine ⟨min c c', lt_min hc hc', ?_⟩
  simp only [smul_add]
  exact (memLp_gain_mono (min_le_left c c') h1).add (memLp_gain_mono (min_le_right c c') h2)

lemma sum {κ : Type*} {s : Finset κ} {u : κ → Config n → ℂ}
    (h : ∀ j ∈ s, HasFasterDecay e D 𝒰 (u j)) :
    HasFasterDecay e D 𝒰 fun x => ∑ j ∈ s, u j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The factors of the sources.** They grow at most like a power, so they cost a part of the
gain. -/
lemma sourceFactor (h𝒞 : IsOpenCone 𝒞) (h𝒰𝒞 : 𝒰 ⊆ 𝒞) {k : ℕ} {s : Config m → Config q → ℂ}
    (hs : IsSourceFactor 𝒞 k s) (hu : HasFasterDecay e D 𝒰 u) :
    HasFasterDecay e D 𝒰 fun x => s (e.leaving x) (e.staying x) * u x := by
  intro K hK𝒰 hK
  obtain ⟨N, f, g, hf, hg, hs⟩ := hs
  obtain ⟨c, hc, h1⟩ := hu K hK𝒰 hK
  have hK𝒞 := hK𝒰.trans h𝒰𝒞
  have hS𝒞 : ∀ X ∈ coneOver K, X ∈ 𝒞 := by
    rintro _ ⟨t, ht, Y, hY, rfl⟩
    exact h𝒞.smul_mem t ht Y (hK𝒞 hY)
  obtain ⟨r, hr, hKr⟩ := exists_le_norm hK fun X hX => h𝒞.ne_zero X (hK𝒞 hX)
  set S : Set (Config n) := {x | e.leaving x ∈ coneOver K} with hS
  set V : Set (Config n) := {x | e.leaving x ∈ 𝒞} with hV
  have mV : MeasurableSet V := (h𝒞.isOpen.preimage e.continuous_leaving).measurableSet
  have mS : MeasurableSet S := e.continuous_leaving.measurable
    (measurableSet_coneOver hK fun X hX => h𝒞.ne_zero X (hK𝒞 hX))
  have hSV : S ⊆ V := fun x hx => hS𝒞 _ hx
  have hexp : Continuous fun x : Config n =>
      Real.exp (-(c / 2 * (‖e.leaving x‖ + ‖e.staying x‖))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (e.continuous_leaving.norm.add e.continuous_staying.norm)).neg
  -- One term.
  have h2 : ∀ ν, MemLp (fun x => Real.exp ((D + c / 2) * ‖e.leaving x‖ + c / 2 * ‖e.staying x‖) •
      ((f ν (e.leaving x) • g ν (e.staying x)) * u x)) 2 (volume.restrict S) := fun ν => by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((hf ν).1.continuousOn.mono hK𝒞)
    obtain ⟨hgc, C, p, hC⟩ := hg ν
    have hf1 : ∀ X ∈ coneOver K, |f ν X| ≤ |M| * r⁻¹ ^ k * ‖X‖ ^ k := by
      rintro _ ⟨t, ht, Y, hY, rfl⟩
      rw [(hf ν).2 t ht Y (hK𝒞 hY), abs_mul, abs_of_nonneg (by positivity), norm_smul,
        Real.norm_of_nonneg ht.le, mul_pow]
      have h3 : 1 ≤ r⁻¹ ^ k * ‖Y‖ ^ k := by
        rw [← mul_pow]
        exact one_le_pow₀ ((one_le_inv_mul₀ hr).2 (hKr Y hY))
      calc t ^ k * |f ν Y| ≤ t ^ k * |M| :=
            mul_le_mul_of_nonneg_left ((hM Y hY).trans (le_abs_self M)) (by positivity)
        _ ≤ t ^ k * |M| * (r⁻¹ ^ k * ‖Y‖ ^ k) := le_mul_of_one_le_right (by positivity) h3
        _ = _ := by ring
    have hc2 := half_pos hc
    have h3 : (fun x => Real.exp ((D + c / 2) * ‖e.leaving x‖ + c / 2 * ‖e.staying x‖) •
        ((f ν (e.leaving x) • g ν (e.staying x)) * u x)) = fun x =>
          (Real.exp (-(c / 2 * (‖e.leaving x‖ + ‖e.staying x‖))) •
            (f ν (e.leaving x) • g ν (e.staying x))) *
              (Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) := by
      funext x
      rw [smul_mul_smul_comm, ← Real.exp_add]
      ring_nf
    rw [h3]
    have hfm : AEStronglyMeasurable (fun x : Config n => f ν (e.leaving x))
        (volume.restrict S) :=
      ((hf ν).1.continuousOn.comp e.continuous_leaving.continuousOn
        fun x hx => hx).mono hSV |>.aestronglyMeasurable mS
    refine h1.of_le_mul (c := |M| * r⁻¹ ^ k * ((c / 2)⁻¹ ^ k * k.factorial) *
      (|C| * ((c / 2)⁻¹ ^ p * p.factorial * Real.exp (c / 2))))
      ((hexp.aestronglyMeasurable.smul (hfm.smul
        (hgc.comp e.continuous_staying).aestronglyMeasurable)).mul h1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem mS] with x hx
    rw [norm_mul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h4 : |f ν (e.leaving x)| ≤ |M| * r⁻¹ ^ k * ((c / 2)⁻¹ ^ k * k.factorial) *
        Real.exp (c / 2 * ‖e.leaving x‖) := by
      refine (hf1 _ hx).trans ?_
      rw [mul_assoc (|M| * r⁻¹ ^ k)]
      exact mul_le_mul_of_nonneg_left (pow_le_mul_exp hc2 k (norm_nonneg _)) (by positivity)
    have h5 : ‖g ν (e.staying x)‖ ≤ |C| * ((c / 2)⁻¹ ^ p * p.factorial * Real.exp (c / 2)) *
        Real.exp (c / 2 * ‖e.staying x‖) := by
      refine (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
      rw [mul_assoc |C|]
      refine mul_le_mul_of_nonneg_left
        ((pow_le_mul_exp hc2 p (by positivity : 0 ≤ 1 + ‖e.staying x‖)).trans (le_of_eq ?_))
        (abs_nonneg _)
      rw [mul_add, mul_one, Real.exp_add]
      ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 (norm_nonneg _) (by positivity))
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    have h6 : Real.exp (-(c / 2 * (‖e.leaving x‖ + ‖e.staying x‖))) *
        (Real.exp (c / 2 * ‖e.leaving x‖) * Real.exp (c / 2 * ‖e.staying x‖)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      ring_nf
    linear_combination (|M| * r⁻¹ ^ k * ((c / 2)⁻¹ ^ k * k.factorial) *
      (|C| * ((c / 2)⁻¹ ^ p * p.factorial * Real.exp (c / 2)))) * h6
  refine ⟨c / 2, half_pos hc, (memLp_finsetSum Finset.univ fun ν _ => h2 ν).ae_eq ?_⟩
  filter_upwards [ae_restrict_mem mS] with x hx
  rw [hs _ (hS𝒞 _ hx), Finset.sum_mul, Finset.smul_sum]

end HasFasterDecay

end MolecularGround
