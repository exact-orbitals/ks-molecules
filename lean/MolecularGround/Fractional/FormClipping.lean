module

public import MolecularGround.Analysis.CosineCutoffs
public import MolecularGround.Analysis.Cutoffs
public import MolecularGround.Analysis.Modulus
public import MolecularGround.Analysis.SobolevSpace

/-!
# Local Sobolev regularity in a closed form domain

Clip the cut core sequence between smooth barriers ±b. Writing the clipping
as (|u+b| - |u-b|)/2 controls its shifted form by the parallelogram law.
Only the potential on the support of the barrier enters the Sobolev bound.
-/

open MeasureTheory Filter Topology UniformSpace
open scoped ENNReal InnerProductSpace

public section

namespace MolecularGround.Fractional

private noncomputable def clip (u b : ℝ) := (1 / 2 : ℝ) * (‖u + b‖ - ‖u - b‖)

private lemma clip_bound (u b : ℝ) : |clip u b| ≤ |b| := by
  unfold clip
  simp only [Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith [abs_sub_abs_le_abs_sub (u + b) (u - b),
    abs_sub_abs_le_abs_sub (u - b) (u + b),
    show |u + b - (u - b)| = 2 * |b| by rw [show u + b - (u - b) = 2 * b by ring,
      abs_mul, abs_of_pos two_pos],
    show |u - b - (u + b)| = 2 * |b| by rw [show u - b - (u + b) = -(2 * b) by ring,
      abs_neg, abs_mul, abs_of_pos two_pos]]

private lemma clip_dist (u v b : ℝ) (h : |v| ≤ b) : |clip u b - v| ≤ |u - v| := by
  have hv := abs_le.mp h
  unfold clip
  simp only [Real.norm_eq_abs]
  rw [abs_le]
  rcases le_total 0 (u + b) with ha|ha <;>
    rcases le_total 0 (u - b) with hb|hb <;>
    (first | rw [abs_of_nonneg ha] | rw [abs_of_nonpos ha]) <;>
    (first | rw [abs_of_nonneg hb] | rw [abs_of_nonpos hb]) <;>
    constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]

variable (d : RealFormData)

/-- Taking the absolute value of a test function does not increase the form. -/
private lemma abs_vector (u : d.Test) :
    ∃ (z : Completion d.Test) (g : Fin 3 → R3 → ℝ),
      d.formEmbed z =ᵐ[volume] (fun x => ‖d.fn u x‖) ∧
      IsLocalH1 Set.univ (fun x => ‖d.fn u x‖) g ∧ ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have ht := d.fn_test u
  have hl := IsLocalH1.of_contDiff ht.smooth (Ω := Set.univ)
  have hn := IsLocalH1.of_hasH1Gradient (hl.hasH1Gradient ht.compact).norm hl.bounded.norm
  have hc : HasCompactSupport (fun x => ‖d.fn u x‖) := ht.compact.norm
  obtain ⟨z, hz, -⟩ := d.domain_of_closureValue (hn.hasH1Gradient hc).memLp
    (hn.hasClosedFormValue d.locallyIntegrable hc)
  refine ⟨z, _, hz ▸ (hn.hasH1Gradient hc).memLp.coeFn_toLp, hn, ?_⟩
  rw [← real_inner_self_eq_norm_sq, d.inner_of_compact hn hn hc hc hz hz,
    ← real_inner_self_eq_norm_sq]
  refine integral_mono (integral_formDensity d.locallyIntegrable _ hn hc hn).1
    (d.integral_testPair u u).1 fun x => ?_
  simp only [formDensity, ← sq, Real.norm_eq_abs, sq_abs]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)) _
  apply sq_le_sq.mpr
  rw [abs_mul, abs_inv, abs_abs]
  exact inv_mul_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) (abs_real_inner_le_norm _ _)

private lemma clip_vector (u b : d.Test) :
    ∃ (z : Completion d.Test) (g : Fin 3 → R3 → ℝ),
      d.formEmbed z =ᵐ[volume] (fun x => clip (d.fn u x) (d.fn b x)) ∧
      IsLocalH1 Set.univ (fun x => clip (d.fn u x) (d.fn b x)) g ∧
      ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨p, _, hp, gp, ep⟩ := abs_vector d (u + b)
  obtain ⟨m, _, hm, gm, em⟩ := abs_vector d (u - b)
  refine ⟨(1 / 2 : ℝ) • (p - m), _, ?_, (gp.sub gm).const_smul (1 / 2), ?_⟩
  · rw [map_smul, map_sub]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (d.formEmbed p - d.formEmbed m),
      Lp.coeFn_sub (d.formEmbed p) (d.formEmbed m), hp, hm] with x hx hy hp' hm'
    rw [hx, Pi.smul_apply, hy, Pi.sub_apply, hp', hm']
    rfl
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [parallelogram_law_with_norm ℝ p m, parallelogram_law_with_norm ℝ u b,
      sq_nonneg ‖p + m‖]

private lemma sobolev_bound (b : d.Test) :
    ∃ C : ℝ, ∀ {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ} {z : Completion d.Test},
      IsLocalH1 Set.univ f g → HasCompactSupport f → d.formEmbed z =ᵐ[volume] f →
      (∀ x, |f x| ≤ |d.fn b x|) →
      (∫ x, f x * f x) + (∫ x, ∑ i, g i x * g i x) ≤ 2 * ‖z‖ ^ 2 + C := by
  let v := fun x => d.v x + d.shift
  have hv : LocallyIntegrable v volume := d.locallyIntegrable.add (locallyIntegrable_const _)
  have hb := d.fn_test b
  have hl := IsLocalH1.of_contDiff hb.smooth (Ω := Set.univ)
  have ib := integrable_mul_of_bounded hv
    ((hl.mul isOpen_univ hl).memLp_top hb.compact.mul_right) hb.compact.mul_right
  refine ⟨(∫ x, d.fn b x * d.fn b x) + 2 * ∫ x, ‖v x * (d.fn b x * d.fn b x)‖,
    fun {f g z} h hc hz hle => ?_⟩
  have hf := h.hasH1Gradient hc
  have h1 := integral_mono hf.memLp.integrable_sq hb.memLp.integrable_sq
    (fun x => sq_le_sq.mpr (hle x))
  have h2 := integral_mono
    (integrable_mul_of_bounded hv ((h.mul isOpen_univ h).memLp_top hc.mul_right)
      hc.mul_right).neg ib.norm (fun x => by
        refine (neg_le_abs (v x * (f x * f x))).trans ?_
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (abs_nonneg _) (hle x))
          (abs_nonneg _))
  have hy := Lp.ext (hz.trans hf.memLp.coeFn_toLp.symm)
  have h3 := d.inner_of_compact h h hc hc hy hy
  rw [real_inner_self_eq_norm_sq] at h3
  have h4 := (integral_formDensity hv 0 h hc h).2
  simp only [formDensity, sub_neg_eq_add, sub_zero, zero_mul, ← sq, Pi.neg_apply, integral_neg, v] at *
  linarith

/-- A locally bounded real vector in the form domain has a Sobolev gradient
after each cosine cutoff. No global bound on the potential term is needed. -/
theorem hasH1Gradient_cut_of_form {θ f : R3 → ℝ} {B : ℝ} (h : IsCosCutoff θ B)
    {y : Completion d.Test} (hy : d.formEmbed y =ᵐ[volume] f)
    (hb : LocallyMemLp Set.univ f ∞) :
    ∃ g, HasH1Gradient (fun x => Real.cos (θ x) * f x) g := by
  let F := fun x => Real.cos (θ x) * f x
  have hF : MemLp F ∞ volume :=
    hb.memLp_smul h.isTest.smooth.continuous h.isTest.compact (Set.subset_univ _)
  have h2 : MemLp F 2 volume := (LocallyMemLp.of_memLp
    ((Lp.memLp (d.formEmbed y)).ae_eq hy) (Ω := Set.univ)).memLp_smul
      h.isTest.smooth.continuous h.isTest.compact (Set.subset_univ _)
  obtain ⟨M, hM, hm⟩ := exists_norm_le_of_memLp_top hF
  obtain ⟨β, ht, -, hβ, V, -, hV, hβV⟩ :=
    exists_cutoff_eq_one isOpen_univ h.isTest.compact.isCompact (Set.subset_univ _)
  let b : d.Test := M • (⟨β, ht⟩ : d.Test)
  have hbar : ∀ᵐ x, |F x| ≤ d.fn b x := by
    filter_upwards [hm] with x hx
    change |Real.cos (θ x) * f x| ≤ M * β x
    by_cases hx' : x ∈ tsupport (fun t => Real.cos (θ t))
    · rw [hβV _ (hV hx'), mul_one]
      exact hx
    · rw [image_eq_zero_of_notMem_tsupport (f := fun t => Real.cos (θ t)) hx', zero_mul,
        abs_zero]
      exact mul_nonneg hM (hβ x).1
  obtain ⟨u, hu⟩ := exists_core_sequence y
  have hu' := d.embedding_tendsto_of_completion hu
  choose w hw hw' using fun k => d.exists_cut_test h (u k)
  choose z g hz hg he using fun k => clip_vector d (w k) b
  let a := fun k x => clip (d.fn (w k) x) (d.fn b x)
  have hc : ∀ k, HasCompactSupport (a k) := fun k =>
    .intro (d.fn_test b).compact.isCompact fun x hx => abs_nonpos_iff.mp
      ((clip_bound _ _).trans (by rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]))
  obtain ⟨W, _, _, _, J, -, hJ, hW, hi⟩ := exists_sobolevSpace ℝ
  choose q hq using fun k => hW _ _ ((hg k).hasH1Gradient (hc k))
  have hlim : Tendsto (fun k => J (q k)) atTop (𝓝 (h2.toLp F)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
      (fun k => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hu'))
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (J (q k)) (h2.toLp F),
      Lp.coeFn_sub (d.testEmbedding (u k)) (d.formEmbed y), hq k, h2.coeFn_toLp,
      d.testEmbedding_ae (u k), hy, hbar] with x h1 h3 h4 h5 h6 h7 h8
    rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, h6, h7, hw, Real.norm_eq_abs]
    refine (clip_dist _ _ _ h8).trans ?_
    unfold F
    rw [← mul_sub, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨C, hC⟩ := sobolev_bound d b
  have hbound : ∀ k, ‖q k‖ ^ 2 ≤ 2 * (‖u k‖ ^ 2 +
      B / 2 * ‖d.testEmbedding (u k)‖ ^ 2 + ‖b‖ ^ 2) + C := by
    intro k
    have hk := (hg k).hasH1Gradient (hc k)
    rw [← real_inner_self_eq_norm_sq, hi hk hk (hq k) (hq k)]
    simp only [Real.inner_apply]
    refine (hC (hg k) (hc k) (hz k) (fun x => clip_bound _ _)).trans ?_
    linarith [he k, hw' k]
  have htend := ((((hu.norm.pow 2).add ((hu'.norm.pow 2).const_mul (B / 2))).add_const
    (‖b‖ ^ 2)).const_mul 2).add_const C
  simp only [Completion.norm_coe] at htend
  obtain ⟨r, hr, -⟩ := exists_limit_of_sum_le J (ι := Unit) (w := fun _ => 1)
    (u := fun k _ => q k) (fun _ => zero_le_one) (fun _ _ => hlim) htend fun k s => by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun _ _ _ => by positivity).trans ?_
      simpa using hbound k
  obtain ⟨G, hG⟩ := hJ (r ())
  exact ⟨G, hG.congr_ae (by rw [hr () one_ne_zero]; exact h2.coeFn_toLp.symm)⟩

end MolecularGround.Fractional
