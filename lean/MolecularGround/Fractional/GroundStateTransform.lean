module

public import MolecularGround.Proofs.LowestOrbital
public import MolecularGround.Analysis.RealFormSpace

/-!
# The ground-state transform

A positive local solution, bounded below on compact sets, identifies the
energy above its eigenvalue with a weighted quotient gradient.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The weak gradient of the quotient by the positive orbital. -/
def quotientGradient (g : R3 → ℝ) (dg : Fin 3 → R3 → ℝ)
    (f : R3 → ℝ) (df : Fin 3 → R3 → ℝ) (a : Fin 3) (x : R3) : ℝ :=
  f x * (-(g x ^ 2)⁻¹ * dg a x) + df a x * (g x)⁻¹

variable {v g : R3 → ℝ} {dg : Fin 3 → R3 → ℝ} {ε : ℝ}

theorem quotient_isLocalH1 {f : R3 → ℝ} {df : Fin 3 → R3 → ℝ}
    (h : IsLocalH1 Set.univ g dg)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x)
    (hf : IsLocalH1 Set.univ f df) :
    IsLocalH1 Set.univ (fun x => f x * (g x)⁻¹) (quotientGradient g dg f df) :=
  hf.mul isOpen_univ (h.inv isOpen_univ (fun K _ hK => hlower K hK))

/-- Positive lower bounds on compact sets imply positivity almost everywhere. -/
theorem ae_pos_of_compact_lower
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x) :
    ∀ᵐ x, 0 < g x := by
  have hball (n : ℕ) : ∀ᵐ x, x ∈ Metric.closedBall 0 (n : ℝ) → 0 < g x := by
    obtain ⟨m, hm, h⟩ := hlower _ (isCompact_closedBall 0 _)
    exact h.mono fun x hx hball => hm.trans_le (hx hball)
  filter_upwards [ae_all_iff.2 hball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa [Metric.mem_closedBall, dist_zero_right] using hn.le)

/-- Test the orbital equation with `f²/g` and expand the square of the
quotient gradient. Both the original and weighted form densities are
integrable when `f` is bounded Sobolev with compact support. -/
theorem groundStateTransform_of_local {f : R3 → ℝ} {df : Fin 3 → R3 → ℝ}
    (h : IsOrbitalSolution v g dg ε) (hv : LocallyIntegrable v volume)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x)
    (hf : IsLocalH1 Set.univ f df) (hc : HasCompactSupport f) :
    Integrable (fun x => ∑ a, (g x * quotientGradient g dg f df a x) ^ 2) volume ∧
    (∫ x, formDensity v ε f df f df x) =
      1 / 2 * ∫ x, ∑ a, (g x * quotientGradient g dg f df a x) ^ 2 := by
  let a := fun x => f x * (f x * (g x)⁻¹)
  let da := fun i x => f x * quotientGradient g dg f df i x + df i x * (f x * (g x)⁻¹)
  have ha : IsLocalH1 Set.univ a da := hf.mul isOpen_univ (quotient_isLocalH1 h.isLocalH1 hlower hf)
  have hac : HasCompactSupport a := hc.mul_right
  obtain ⟨ia, ha₀⟩ := integral_formDensity hv ε ha hac h.isLocalH1
  have heq := h.equation _ _ ha hac
  rw [heq, sub_self] at ha₀
  have e : (fun x => formDensity v ε f df f df x - formDensity v ε a da g dg x) =ᵐ[volume]
      fun x => 1 / 2 * ∑ i, (g x * quotientGradient g dg f df i x) ^ 2 := by
    filter_upwards [ae_pos_of_compact_lower hlower] with x hx
    dsimp only [formDensity, a, da, quotientGradient]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    field_simp [hx.ne']
    ring
  have i := (integral_formDensity hv ε hf hc hf).1
  have iw := (i.sub ia).congr e
  refine ⟨?_, ?_⟩
  · have iw' := iw.const_mul 2
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using iw'
  · have hw := integral_congr_ae e
    rw [integral_sub i ia, ha₀, sub_zero, integral_const_mul] at hw
    exact hw

/-- The shifted core energy is the weighted quotient energy. -/
theorem groundStateTransform {f : R3 → ℝ}
    (h : IsOrbitalSolution v g dg ε) (hv : LocallyIntegrable v volume)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x)
    (hf : IsTest f) :
    potentialForm v f - ε * (∫ x, f x ^ 2) =
      1 / 2 * ∫ x, ∑ a, (g x * quotientGradient g dg f (fun i x => partialDeriv i f x) a x) ^ 2 := by
  have hf' := IsLocalH1.of_contDiff (Ω := Set.univ) hf.smooth
  have hq := (groundStateTransform_of_local h hv hlower hf' hf.compact).2
  rw [(integral_formDensity hv ε hf' hf.compact hf').2] at hq
  simpa only [potentialForm, Real.norm_eq_abs, sq_abs, ← sq] using hq

/-- The eigenvalue of a positive orbital bounds its form below on the core. -/
theorem potentialForm_ge_groundState {f : R3 → ℝ}
    (h : IsOrbitalSolution v g dg ε) (hv : LocallyIntegrable v volume)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x)
    (hf : IsTest f) : ε * (∫ x, f x ^ 2) ≤ potentialForm v f := by
  apply sub_nonneg.mp
  rw [groundStateTransform h hv hlower hf]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A weighted quotient gradient cannot have a nonzero `L²` limit when the
test functions converge to zero in `L²`. On a compact test support we divide
the test by `g` and use the weak gradient equation. -/
theorem weightedQuotientLimit_eq_zero {f : ℕ → R3 → ℝ} {W : R3 → ℝ} {a : Fin 3}
    (hg : IsLocalH1 Set.univ g dg)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x)
    (hf : ∀ k, IsTest (f k)) (hzero : L2Limit Set.univ f (fun _ => 0))
    (hW : L2Limit Set.univ (fun k x => g x *
      quotientGradient g dg (f k) (fun i y => partialDeriv i (f k) y) a x) W) :
    W =ᵐ[volume] 0 := by
  have hi := hg.inv isOpen_univ fun K _ hK => hlower K hK
  have hloc : LocallyIntegrable (fun x => (g x)⁻¹ * W x) volume := by
    refine locallyIntegrable_iff.2 fun K hK => ?_
    have hWl := (hW.memLp_limit.locallyIntegrable one_le_two).integrableOn_isCompact hK
    have hl := hi.bounded K (Set.subset_univ K) hK
    exact hWl.smul_of_top_right hl
  have hvanish : (fun x => (g x)⁻¹ * W x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun η hη hc => ?_
    let t : IsTest η := ⟨hη, hc⟩
    have hηL := IsLocalH1.of_contDiff (Ω := Set.univ) hη
    have ht := (hηL.mul isOpen_univ hi).hasH1Gradient hc.mul_right
    have ht' := ((IsLocalH1.of_contDiff (Ω := Set.univ) (t.partialDeriv a).smooth).mul
      isOpen_univ hi).hasH1Gradient (t.partialDeriv a).compact.mul_right
    have hleft := hW.tendsto_integral_smul ht.memLp
    have hright := (hzero.tendsto_integral_smul ht'.memLp).neg
    have he (k : ℕ) : (∫ x, (η x * (g x)⁻¹) • (g x *
        quotientGradient g dg (f k) (fun i y => partialDeriv i (f k) y) a x)) =
        -(∫ x, (partialDeriv a η x * (g x)⁻¹) • f k x) := by
      have hq := quotient_isLocalH1 hg hlower (IsLocalH1.of_contDiff (hf k).smooth)
      have hw := hq.weak η t (Set.subset_univ _) a
      have he₁ : (∫ x, (η x * (g x)⁻¹) • (g x *
          quotientGradient g dg (f k) (fun i y => partialDeriv i (f k) y) a x)) =
          ∫ x, η x • quotientGradient g dg (f k) (fun i y => partialDeriv i (f k) y) a x := by
        refine integral_congr_ae ((ae_pos_of_compact_lower hlower).mono fun x hx => ?_)
        simp only [smul_eq_mul]
        field_simp [hx.ne']
      rw [he₁, ← neg_neg (∫ x, η x • _), ← hw]
      simp only [smul_eq_mul, mul_assoc]
      refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
      ring
    have hezero := tendsto_nhds_unique hleft (hright.congr (fun k => (he k).symm))
    simpa only [smul_eq_mul, mul_assoc, mul_zero, integral_zero, neg_zero] using hezero
  filter_upwards [hvanish, ae_pos_of_compact_lower hlower] with x hx hp
  exact (mul_eq_zero.1 hx).resolve_left (inv_ne_zero hp.ne')

/-- The transformed core form is closable. Its weighted gradients are
`L²`-Cauchy, and each component has zero limit by the compact test pairing. -/
theorem groundStateTransform_inClosableClass
    (h : IsOrbitalSolution v g dg ε) (hv : LocallyIntegrable v volume)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x) :
    InClosableClass ℝ v := by
  refine ⟨hv, ⟨-ε, fun f hf => ?_⟩, ?_⟩
  · simpa only [neg_neg, Real.norm_eq_abs, sq_abs] using potentialForm_ge_groundState h hv hlower hf
  intro f hf hzero
  let D (f : R3 → ℝ) (a : Fin 3) (x : R3) :=
    g x * quotientGradient g dg f (fun i y => partialDeriv i f y) a x
  have hmem (k : ℕ) : MemLp (f k) 2 volume := (hf.1 k).memLp
  have hzeroL : L2Limit Set.univ f (fun _ => 0) :=
    ⟨hmem, MemLp.zero', hzero, by simp, by simp⟩
  have hDint {z : R3 → ℝ} (hz : IsTest z) : Integrable (fun x => ∑ a, (D z a x) ^ 2) volume :=
    (groundStateTransform_of_local h hv hlower (IsLocalH1.of_contDiff hz.smooth) hz.compact).1
  have hDmem {z : R3 → ℝ} (hz : IsTest z) (a : Fin 3) : MemLp (D z a) 2 volume := by
    have hq := (quotient_isLocalH1 h.isLocalH1 hlower
      (IsLocalH1.of_contDiff hz.smooth)).hasH1Gradient hz.compact.mul_right
    have hm : AEStronglyMeasurable (D z a) volume := h.hasH1Gradient.memLp.aestronglyMeasurable.mul
      (hq.memLp_gradient a).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ((hDint hz).mono' (hm.pow 2) (ae_of_all _ fun x => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (D z j x)) (Finset.mem_univ a)
  have hDiff (j k : ℕ) (a : Fin 3) (x : R3) : D (f j - f k) a x = D (f j) a x - D (f k) a x := by
    simp only [D, quotientGradient, Pi.sub_apply, partialDeriv_sub (hf.1 j) (hf.1 k)]
    ring
  have hsum : Tendsto (fun p : ℕ × ℕ => ∫ x, ∑ a, (D (f p.1 - f p.2) a x) ^ 2) atTop (𝓝 0) := by
    have hz := hzero.tendsto_integral_sub_sq hmem
    simp only [Real.norm_eq_abs, sq_abs] at hz
    have he := ((hf.2.sub (hz.const_mul ε)).const_mul 2)
    simp only [mul_zero, sub_zero] at he
    refine he.congr fun p => ?_
    have ht := groundStateTransform h hv hlower (isTest_sub (hf.1 p.1) (hf.1 p.2))
    change potentialForm v (f p.1 - f p.2) - ε * (∫ x, (f p.1 x - f p.2 x) ^ 2) =
      (1 / 2) * ∫ x, ∑ a, (D (f p.1 - f p.2) a x) ^ 2 at ht
    linarith
  have hcomponent (a : Fin 3) : Tendsto (fun k => ∫ x, (D (f k) a x) ^ 2) atTop (𝓝 0) := by
    let B (k : ℕ) := (hDmem (hf.1 k) a).toLp (D (f k) a)
    have hnorm (j k : ℕ) : ‖B j - B k‖ ^ 2 = ∫ x, (D (f j - f k) a x) ^ 2 := by
      dsimp only [B]
      rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm_sq]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change ‖D (f j) a x - D (f k) a x‖ ^ 2 = (D (f j - f k) a x) ^ 2
        rw [hDiff, Real.norm_eq_abs, sq_abs]
      · exact (hDmem (hf.1 j) a).sub (hDmem (hf.1 k) a)
    have hC : CauchySeq B := cauchySeq_iff_norm_sq.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => sq_nonneg _) (fun p => by
          rw [hnorm]
          refine integral_mono ((hDmem (isTest_sub (hf.1 p.1) (hf.1 p.2)) a).integrable_sq)
            (hDint (isTest_sub (hf.1 p.1) (hf.1 p.2))) fun x => ?_
          exact Finset.single_le_sum (fun j _ => sq_nonneg (D (f p.1 - f p.2) j x)) (Finset.mem_univ a)))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
    have hz' : L2Limit Set.univ (fun k => D (f k) a) z := by
      have hzp : MemLp z 2 volume := Lp.memLp z
      refine ⟨fun k => hDmem (hf.1 k) a, hzp, ?_, by simp, by simp⟩
      rw [← Lp.toLp_coeFn z hzp] at hz
      exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ z hzp).1 hz
    have hvz := weightedQuotientLimit_eq_zero h.isLocalH1 hlower hf.1 hzeroL hz'
    have hh := hz'.tendsto_integral_sq
    rw [integral_congr_ae (hvz.mono fun x hx => by simp [hx] : (fun x => ‖z x‖ ^ 2) =ᵐ[volume] fun _ => 0),
      integral_zero] at hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  have hD := (tendsto_finsetSum Finset.univ fun a _ => hcomponent a).const_mul (1 / 2)
  simp only [Finset.sum_const_zero, mul_zero] at hD
  have hf₀ := (hzeroL.tendsto_integral_sq.const_mul ε)
  simp only [norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero, Real.norm_eq_abs, sq_abs] at hf₀
  refine (hD.add hf₀).congr (fun k => ?_) |>.trans_eq (by norm_num)
  rw [← integral_finsetSum _ fun a _ => (hDmem (hf.1 k) a).integrable_sq]
  have he := groundStateTransform h hv hlower (hf.1 k)
  change potentialForm v (f k) - ε * (∫ x, f k x ^ 2) = 1 / 2 * ∫ x, ∑ a, (D (f k) a x) ^ 2 at he
  linarith

/-- Complex core closability follows by splitting real and imaginary parts. -/
theorem groundStateTransform_inClosableClass_complex
    (h : IsOrbitalSolution v g dg ε) (hv : LocallyIntegrable v volume)
    (hlower : ∀ K : Set R3, IsCompact K → ∃ m > 0, ∀ᵐ x, x ∈ K → m ≤ g x) :
    InClosableClass ℂ v :=
  (inClosableClass_complex_iff_real v).2 (groundStateTransform_inClosableClass h hv hlower)

end MolecularGround.Fractional
