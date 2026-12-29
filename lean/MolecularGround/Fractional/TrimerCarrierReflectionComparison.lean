module

public import MolecularGround.Fractional.TrimerCarrierBarrierTerms
public import MolecularGround.Fractional.TrimerCarrierMaximum
public import MolecularGround.Fractional.TrimerAngularReflectionInvariant

/-! Chord reflection comparison for the same signed centered carrier. -/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem carrierChordBarrier_continuous {D A K η Y₀ : ℝ} (hD : D ≠ 0)
    (n m : R3) : Continuous (carrierChordBarrier D A K η Y₀ n m) := by
  have hY := exteriorInverseRadius_continuous hD
  have hs := exteriorChordHeight_continuous hD n
  have hq := exteriorChordSquared_continuous hD m
  exact ((continuous_const.mul (hs.sub ((hs.pow 2).div_const 2))).add
    (continuous_const.mul (hq.add (continuous_const.mul ((hY.sub continuous_const).pow 2))))).add
      (continuous_const.div hY (fun x => div_ne_zero (pow_ne_zero 2 hD)
        ((sq_pos_of_ne_zero hD).trans_le (le_max_left _ _)).ne'))

private theorem carrierChordBarrier_smooth_at {D A K η Y₀ : ℝ} {x n m : R3}
    (hD : D ≠ 0) (hx : D ^ 2 < ‖x‖) : ContDiffAt ℝ ∞ (carrierChordBarrier D A K η Y₀ n m) x := by
  have hr : 0 < ‖x‖ := (sq_nonneg D).trans_lt hx
  let Y := fun y : R3 => D ^ 2 / ‖y‖
  let s := fun y : R3 => D * ⟪n, ‖y‖⁻¹ • y⟫_ℝ
  let q := fun y : R3 => 2 * D ^ 2 * (1 - ⟪m, ‖y‖⁻¹ • y⟫_ℝ)
  have hNorm := contDiffAt_norm (n := ∞) ℝ (norm_ne_zero_iff.mp hr.ne')
  have hDir : ContDiffAt ℝ ∞ (fun y : R3 => ‖y‖⁻¹ • y) x :=
    (hNorm.inv hr.ne').smul contDiffAt_id
  have hs : ContDiffAt ℝ ∞ s x := contDiffAt_const.mul ((innerSL ℝ n).contDiff.contDiffAt.comp x hDir)
  have hq : ContDiffAt ℝ ∞ q x := contDiffAt_const.mul
    (contDiffAt_const.sub ((innerSL ℝ m).contDiff.contDiffAt.comp x hDir))
  have hY : ContDiffAt ℝ ∞ Y x := contDiffAt_const.div hNorm hr.ne'
  have hSmooth : ContDiffAt ℝ ∞
      (fun y => A * (s y - (s y) ^ 2 / 2) + K * (q y + 4 * (Y y - Y₀) ^ 2) + η / Y y) x :=
    ((contDiffAt_const.mul (hs.sub ((hs.pow 2).div_const 2))).add
      (contDiffAt_const.mul (hq.add (contDiffAt_const.mul ((hY.sub contDiffAt_const).pow 2))))).add
      (contDiffAt_const.div hY (div_ne_zero (pow_ne_zero 2 hD) hr.ne'))
  apply hSmooth.congr_of_eventuallyEq
  have hb : ∀ᶠ y : R3 in 𝓝 x, D ^ 2 < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  filter_upwards [hb] with y hy
  simp only [s, q, Y, carrierChordBarrier, exteriorChordHeight, exteriorChordSquared,
    exteriorDirection, exteriorInverseRadius, max_eq_right hy.le]

private theorem carrierHalfShell_interior_norm {D δ : ℝ} (hD : D ≠ 0) {x n m : R3}
    (hx : x ∈ interior (carrierHalfShell D δ n m)) :
    D ^ 2 < ‖x‖ := by
  have h' := (interior_subset hx).1
  have hr : 0 < ‖x‖ := (sq_pos_of_ne_zero hD).trans_le h'
  by_contra! hl
  have hE : ‖x‖ = D ^ 2 := hl.antisymm h'
  have hLoc : IsLocalMin (fun y : R3 => ‖y‖) x := by
    have he := mem_interior_iff_mem_nhds.mp hx
    filter_upwards [he] with y hy
    rw [hE]
    exact hy.1
  have h := congrArg (fun L : R3 →L[ℝ] ℝ => L x) hLoc.fderiv_eq_zero
  rw [fderiv_norm_apply (norm_ne_zero_iff.mp hr.ne'), real_inner_self_eq_norm_sq] at h
  have hP : 0 < ‖x‖ ^ 2 / ‖x‖ := by positivity
  exact hP.ne' h

private theorem shellChordHeight_mem {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    {n m x : R3} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hperp : ⟪n, m⟫_ℝ = 0)
    (hx : x ∈ carrierHalfShell D δ n m) : exteriorChordHeight D n x ∈ Icc 0 1 := by
  let u := exteriorDirection D x
  have hu : ‖u‖ = 1 := (carrierHalfShell_radial hD.ne' hδ hx).2.1
  have hM : |⟪n, u⟫_ℝ| ≤ ‖u - m‖ := by
    have h := abs_real_inner_le_norm n (u - m)
    rwa [inner_sub_right, hperp, sub_zero, hn, one_mul] at h
  have hQ : (D * ‖u - m‖) ^ 2 = exteriorChordSquared D m x := by
    rw [mul_pow, norm_sub_sq_real, hu, hm, real_inner_comm m u]
    change _ = 2 * D ^ 2 * (1 - ⟪m, u⟫_ℝ)
    ring
  have hC : D * ‖u - m‖ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [hQ, one_pow]
    exact hx.2.2.2
  exact ⟨hx.2.2.1, (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM) hD.le).trans hC⟩

/-- Comparison for a fixed pair of unit directions on the centered carrier.
The cap coverage and the signed error's uniform amplitude and source bound
are the remaining physical inputs. The regularizer is removed with the
evaluation radius fixed. -/
theorem centeredCarrier_chordLipschitz {D κ p M C : ℝ} (hD : 2 ≤ D)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    {Ω : Set R3} (hΩ : IsOpen Ω) {E : R3 → ℝ} (hE : ContDiffOn ℝ ∞ E Ω)
    (hAmp : ∀ x ∈ Ω, |E x| ≤ M)
    (hSource : ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ C)
    {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hsum : a + b ≠ 0)
    (hNear : D * ‖a - b‖ ≤ 1) {r : ℝ} (hr : 2 * D ^ 2 ≤ r)
    (hCap : ∀ δ > 0, carrierHalfShell D δ (‖a - b‖⁻¹ • (a - b)) (‖a + b‖⁻¹ • (a + b)) ⊆
      Ω ∩ (angularBisectorReflection a b) ⁻¹' Ω) :
    |E (r • a) - E (r • b)| ≤
      (carrierChordSlope D κ p (2 * M) C + 4 * M) * (D * ‖a - b‖ / 2) := by
  let n : R3 := ‖a - b‖⁻¹ • (a - b)
  let m : R3 := ‖a + b‖⁻¹ • (a + b)
  let T := angularBisectorReflection a b
  let x₀ : R3 := r • a
  let Y₀ := D ^ 2 / r
  let K := 2 * M
  let A := carrierChordSlope D κ p K C
  let s := D * ‖a - b‖ / 2
  let q := 2 * D ^ 2 * (1 - ⟪m, a⟫_ℝ)
  let d := fun x => E x - E (T x)
  let w := fun x : R3 => carrierWeight κ p ‖x‖
  have hd₀ : 0 < D := by linarith
  have hr₀ : 0 < r := (by positivity : 0 < 2 * D ^ 2).trans_le hr
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := carrierChordSlope_nonneg D κ p hK hC
  have hY₀ : 0 < Y₀ := div_pos (sq_pos_of_ne_zero hd₀.ne') hr₀
  have hY₀' : Y₀ ≤ 1 / 2 := by
    apply (div_le_iff₀ hr₀).2
    linarith only [hr]
  obtain ⟨hn, hm, hHeight, hq₀, hqS⟩ := chordMidpoint_bounds hd₀ ha hb hab hsum
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith only [hNear]
  change q ≤ 2 * s ^ 2 at hqS
  have hq₁ : q ≤ 1 := by
    have hh : s ≤ 1 / 2 := by dsimp [s]; linarith only [hNear]
    nlinarith only [hqS, pow_le_pow_left₀ hs₀ hh 2]
  have hperp : ⟪n, m⟫_ℝ = 0 := by
    change ⟪‖a - b‖⁻¹ • (a - b), ‖a + b‖⁻¹ • (a + b)⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right]
    have H : ⟪a - b, a + b⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm a b,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb]
      ring
    rw [H, mul_zero, mul_zero]
  have hMirror {x : R3} (hx : D ^ 2 ≤ ‖x‖) (hz : exteriorChordHeight D n x = 0) :
      T x = x := by
    have hPos : 0 < ‖x‖ := (sq_pos_of_ne_zero hd₀.ne').trans_le hx
    have ht : ⟪a - b, x⟫_ℝ = 0 := by
      change D * ⟪n, (max (D ^ 2) ‖x‖)⁻¹ • x⟫_ℝ = 0 at hz
      rw [max_eq_right hx, real_inner_smul_right] at hz
      have h2 := (mul_eq_zero.mp hz).resolve_left hd₀.ne'
      have h3 := (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hPos.ne')
      change ⟪‖a - b‖⁻¹ • (a - b), x⟫_ℝ = 0 at h3
      rw [real_inner_smul_left] at h3
      exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)))
    exact angularBisector_fixed (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ht)
  have hxNorm : ‖x₀‖ = r := by simp [x₀, norm_smul, Real.norm_of_nonneg hr₀.le, ha]
  have hxOuter : D ^ 2 ≤ ‖x₀‖ := by
    rw [hxNorm]
    nlinarith only [hr, sq_nonneg D]
  have hxDir : exteriorDirection D x₀ = a := by
    rw [exteriorDirection, max_eq_right hxOuter, hxNorm]
    change r⁻¹ • (r • a) = a
    rw [smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]
  have hNormalAt : exteriorChordHeight D n x₀ = s := by rw [exteriorChordHeight, hxDir, hHeight]
  have hChordAt : exteriorChordSquared D m x₀ = q := by rw [exteriorChordSquared, hxDir]
  have hYAt : exteriorInverseRadius D x₀ = Y₀ := by
    rw [exteriorInverseRadius, max_eq_right hxOuter, hxNorm]
  have hSwap : T x₀ = r • b := by
    change T (r • a) = _
    rw [T.map_smul, (angularBisector_swaps (ha.trans hb.symm)).1]
  rw [show 4 * M = 2 * K by dsimp only [K]; ring]
  change |E x₀ - E (r • b)| ≤ (A + 2 * K) * s
  rw [← hSwap]
  change |d x₀| ≤ _
  apply sphereChordBarrier_removeCutoff hA hK hY₀ hs₀ hs₁ hqS
  intro η hη
  let δ := min (Y₀ / 2) (η / (K + 1))
  have hδ : 0 < δ := lt_min (half_pos hY₀) (div_pos hη (by positivity))
  have hδη : δ ≤ η / (K + 1) := min_le_right _ _
  have hδY : δ ≤ Y₀ := (min_le_left _ _).trans (by linarith only [hY₀])
  let Q := carrierHalfShell D δ n m
  let F := carrierChordBarrier D A K η Y₀ n m
  have hxQ : x₀ ∈ Q := by
    refine ⟨hxOuter, ?_, by rw [hNormalAt]; exact hs₀, by rw [hChordAt]; exact hq₁⟩
    rw [hxNorm]
    apply (le_div_iff₀ hδ).2
    exact (mul_le_mul_of_nonneg_left hδY hr₀.le).trans_eq (by
      dsimp only [Y₀]
      field_simp [hr₀.ne'])
  have hQ := carrierHalfShell_compact hd₀.ne' δ n m
  have hS : Q ⊆ Ω ∩ T ⁻¹' Ω := hCap δ hδ
  have hSmoothD : ContDiffOn ℝ ∞ d Q :=
    (hE.mono fun x hx => (hS hx).1).sub
      (hE.comp T.contDiff.contDiffOn ((show Q ⊆ T ⁻¹' Ω from fun x hx => (hS hx).2)))
  have hF := carrierChordBarrier_continuous hd₀.ne' (A := A) (K := K) (η := η) (Y₀ := Y₀) n m
  have hFace (x : R3) (hx : x ∈ Q) (hxb : x ∉ interior Q) : |d x| ≤ F x := by
    have hxR := carrierHalfShell_radial hd₀.ne' hδ hx
    have hY := hxR.2.2
    have hs := shellChordHeight_mem hd₀ hδ hn hm hperp hx
    have hOsc : |d x| ≤ K := (abs_sub _ _).trans (add_le_add (hAmp x (hS hx).1)
      (hAmp (T x) (hS hx).2)) |>.trans_eq (by dsimp [K]; ring)
    have hCase := carrierHalfShell_boundary hd₀.ne' hδ hx hxb
    have hYP : 0 < exteriorInverseRadius D x := hδ.trans_le hY.1
    have hBnd : (exteriorChordHeight D n x = 0 ∧ d x = 0) ∨
        exteriorChordSquared D m x = 1 ∨ exteriorInverseRadius D x = 1 ∨
          K ≤ η / exteriorInverseRadius D x := by
      rcases hCase with hsz | hqz | hYz | hδz
      · exact Or.inl ⟨hsz, by dsimp only [d]; rw [hMirror hx.1 hsz, sub_self]⟩
      · exact Or.inr (Or.inl hqz)
      · exact Or.inr (Or.inr (Or.inl hYz))
      · right; right; right
        rw [hδz]
        apply (le_div_iff₀ hδ).2
        have H := (le_div_iff₀ (by positivity : 0 < K + 1)).mp hδη
        nlinarith only [H, hδ]
    have hSq : 0 ≤ exteriorChordSquared D m x := by
      unfold exteriorChordSquared
      have h := real_inner_le_norm m (exteriorDirection D x)
      rw [hm, hxR.2.1, mul_one] at h
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
    have hsTerm : 0 ≤ A * (exteriorChordHeight D n x - exteriorChordHeight D n x ^ 2 / 2) := by
      apply mul_nonneg hA
      nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.1]
    have htTerm : 0 ≤ K * (4 * (exteriorInverseRadius D x - Y₀) ^ 2) := by positivity
    have htReg : 0 ≤ η / exteriorInverseRadius D x := by positivity
    dsimp only [F, carrierChordBarrier]
    rcases hBnd with ⟨_, hsz⟩ | hqz | hYz | hδz
    · rw [hsz, abs_zero]
      exact add_nonneg (add_nonneg hsTerm (mul_nonneg hK (add_nonneg hSq (by positivity)))) htReg
    · rw [hqz]
      nlinarith only [hsTerm, htTerm, htReg, hOsc]
    · have hHeightY : 1 ≤ 4 * (exteriorInverseRadius D x - Y₀) ^ 2 := by
        have H := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ))
          (show (1 / 2 : ℝ) ≤ exteriorInverseRadius D x - Y₀ by linarith only [hYz, hY₀']) 2
        linarith
      nlinarith only [hsTerm, htReg, hOsc, mul_nonneg hK hSq, mul_le_mul_of_nonneg_left hHeightY hK]
    · nlinarith only [hsTerm, htTerm, hOsc, mul_nonneg hK hSq, hδz]
  have hLocal (x : R3) (hx : x ∈ interior Q) :
      D ^ 2 < ‖x‖ ∧ ContDiffAt ℝ 2 d x ∧ ContDiffAt ℝ 2 F x := by
    have hR := carrierHalfShell_interior_norm hd₀.ne' hx
    refine ⟨hR, (hSmoothD.contDiffAt (mem_interior_iff_mem_nhds.mp hx)).of_le (by simp),
      (carrierChordBarrier_smooth_at hd₀.ne' hR).of_le (by simp)⟩
  have hInterior (x : R3) (hx : x ∈ interior Q) :
      |scaledCarrierGauge D κ p d x| ≤ 2 * C ∧ scaledCarrierGauge D κ p F x ≤ -2 * C - 1 := by
    have hxQ' := interior_subset hx
    have hxP := (carrierHalfShell_radial hd₀.ne' hδ hxQ').1
    let u : R3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      change ‖‖x‖⁻¹ • x‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxP.le), inv_mul_cancel₀ hxP.ne']
    have hu' : ‖x‖ • u = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hxP.ne', one_smul]
    have h1 : ‖x‖ • u ∈ Ω := by rw [hu']; exact (hS hxQ').1
    have h2 : T (‖x‖ • u) ∈ Ω := by rw [hu']; exact (hS hxQ').2
    have hL := hSource (‖x‖ • u) h1
    have hR := hSource (T (‖x‖ • u)) h2
    simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg x), hu, mul_one,
      T.norm_map, scaledCarrierGauge] at hL hR
    have hdiff := carrierGauge_reflectedSource_bound T hΩ hE hu hxP h1 h2 hL hR
    rw [hu'] at hdiff
    exact ⟨hdiff, carrierChordBarrier_strict hD (hLocal x hx).1 hK hC hη.le hp hκ hn hm
      ⟨hY₀.le, hY₀'⟩ (shellChordHeight_mem hd₀ hδ hn hm hperp hxQ')⟩
  have hOne := scaledGauge_compare (w := w) (D := D) hQ (hSmoothD.continuousOn.sub hF.continuousOn)
    (fun x hx => (hLocal x hx).2.1.sub (hLocal x hx).2.2)
    (fun x hx hxb => sub_nonpos.mpr ((le_abs_self _).trans (hFace x hx hxb)))
    (fun x hx => by
      change 0 < scaledCarrierGauge D κ p (fun y => d y - F y) x
      rw [scaledCarrierGauge_sub D κ p (hLocal x hx).2.1 (hLocal x hx).2.2]
      linarith only [(abs_le.mp (hInterior x hx).1).1, (hInterior x hx).2]) x₀ hxQ
  have hTwo := scaledGauge_compare (w := w) (D := D) hQ (hSmoothD.continuousOn.neg.sub hF.continuousOn)
    (fun x hx => (hLocal x hx).2.1.neg.sub (hLocal x hx).2.2)
    (fun x hx hxb => sub_nonpos.mpr ((neg_le_abs _).trans (hFace x hx hxb)))
    (fun x hx => by
      change 0 < scaledCarrierGauge D κ p (fun y => -d y - F y) x
      rw [scaledCarrierGauge_sub D κ p (hLocal x hx).2.1.neg (hLocal x hx).2.2]
      have hNeg := scaledCarrierGauge_const_mul D κ p (-1) (hLocal x hx).2.1
      simp only [neg_one_mul] at hNeg
      rw [hNeg]
      linarith only [(abs_le.mp (hInterior x hx).1).2, (hInterior x hx).2]) x₀ hxQ
  change d x₀ - F x₀ ≤ 0 at hOne
  change -d x₀ - F x₀ ≤ 0 at hTwo
  have H : |d x₀| ≤ F x₀ := abs_le.mpr ⟨by linarith only [hTwo], sub_nonpos.mp hOne⟩
  simpa only [F, carrierChordBarrier, hNormalAt, hChordAt, hYAt, sub_self,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using H

end MolecularGround.Fractional.ReciprocalCrossing
