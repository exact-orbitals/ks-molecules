module

public import MolecularGround.Analysis.HolomorphicAverages
public import MolecularGround.Analysis.SectorBound
public import MolecularGround.Analysis.ComplexRadius
public import MolecularGround.Analysis.SlowElectron

/-!
# The continued function in the sector of complex scales

On a compact patch of configurations, the continued function at the scale `κ` is multiplied by
`e^{D S R}`, where `R` is the complex radius. The maximum principle in a sector improves the bounds
of `IsFastContinuation` (`eLpNorm_scaledWave_le`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {mol : Molecule} {D c C : ℝ} {Ψ : Config n → ℂ}
  {u : ℝ → Config n → ℂ} {P : Set (Config n)}

/-- A compact set of configurations in which electron `j` and the others are at distances of order
one, and the others are separated. -/
structure IsPatch (j : Fin n) (c : ℝ) (P : Set (Config n)) : Prop where
  compact : IsCompact P
  others_ge : ∀ x ∈ P, 4 / 5 ≤ ‖others j x‖
  others_le : ∀ x ∈ P, ‖others j x‖ ≤ 8 / 5
  pos_ge : ∀ x ∈ P, 4 / 5 ≤ ‖pos x j‖
  pos_le : ∀ x ∈ P, ‖pos x j‖ ≤ 8 / 5
  separated : ∀ x ∈ P, ∀ i, i ≠ j → c * ‖others j x‖ < ‖pos x i‖ ∧
    ∀ k, k ≠ j → k ≠ i → c * ‖others j x‖ < ‖pos x i - pos x k‖

lemma IsPatch.rescale_mem (hP : IsPatch j c P) (hC : 1 ≤ C) {a S t : ℝ} (hS : 2 * C ≤ S)
    (ha : 2 * C * S < a) (ht : C * (1 + |t|) ^ C < 4 / 5 * a) {x : Config n} (hx : x ∈ P) :
    rescale j a S x ∈ fastRegion j c C t := by
  have h1 := hP.others_ge x hx
  have h2 := hP.pos_ge x hx
  have h3 := hP.pos_le x hx
  have hS0 : 0 < S := by linarith
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  have h4 : ‖others j (rescale j a S x)‖ = a * ‖others j x‖ := by
    rw [others_rescale, norm_smul, Real.norm_of_nonneg ha0.le]
  have h5 : ‖pos (rescale j a S x) j‖ = S * ‖pos x j‖ := by
    rw [pos_rescale_self, norm_smul, Real.norm_of_nonneg hS0.le]
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · rw [h5]
    nlinarith
  · rw [h4, h5]
    have h6 : C * (S * ‖pos x j‖) ≤ C * (S * (8 / 5)) := by gcongr
    nlinarith
  · rw [h4]
    nlinarith
  · obtain ⟨h6, h7⟩ := hP.separated x hx i hi
    rw [h4, pos_rescale_of_ne hi]
    refine ⟨?_, fun k hk hki => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ha0.le]
      nlinarith
    · rw [pos_rescale_of_ne hk, ← smul_sub, norm_smul, Real.norm_of_nonneg ha0.le]
      nlinarith [h7 k hk hki]

/-- The bound of the continued function on a patch at the scale `S`. -/
lemma IsFastContinuation.eLpNorm_rescale_le (h : IsFastContinuation mol D j c C Ψ u)
    (hP : IsPatch j c P) (hC : 1 ≤ C) {a S t : ℝ} (hS : 2 * C ≤ S) (ha : 2 * C * S < a)
    (ht : C * (1 + |t|) ^ C < 4 / 5 * a) :
    eLpNorm (fun x => Real.exp (D * (a * ‖others j x‖)) • u t (rescale j a S x)) 2
      (volume.restrict P) ≤
      ENNReal.ofReal (Real.exp (C * a ^ (1 / 3 : ℝ) + C * (1 + |t|) ^ C)) := by
  have hS1 : 2 ≤ S := by linarith
  have ha1 : 4 ≤ a := by nlinarith
  have h1 := eLpNorm_comp_rescale_le (j := j) (a := a) (b := S) (by linarith) (by linarith)
    (fun y => Real.exp (D * ‖others j y‖) • u t y) P
  have h2 : ∀ x, ‖others j (rescale j a S x)‖ = a * ‖others j x‖ := fun x => by
    rw [others_rescale, norm_smul, Real.norm_of_nonneg (by linarith)]
  simp only [h2] at h1
  refine h1.trans ((eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)).trans
    ((h.bound t (4 / 5 * a) (by linarith)).trans ?_))
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hP.rescale_mem hC hS ha ht hx, ?_, ?_⟩
    · rw [h2]
      nlinarith [hP.others_ge x hx]
    · rw [h2]
      nlinarith [hP.others_le x hx]
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    gcongr
    linarith

/-- The bound of the given function on a patch at the scale `S`. -/
lemma IsFastContinuation.eLpNorm_rescale_zero_le (h : IsFastContinuation mol D j c C Ψ u)
    (hP : IsPatch j c P) (hC : 1 ≤ C) {q S : ℝ} (hS : 2 ≤ S) (hq : 1 ≤ q) :
    eLpNorm (fun x => Real.exp (D * ‖rescale j (q * S) S x‖) • u 0 (rescale j (q * S) S x)) 2
      (volume.restrict P) ≤ ENNReal.ofReal (Real.exp (2 * C * (q * S) ^ (1 / 3 : ℝ))) := by
  have ha1 : 2 ≤ q * S := by nlinarith
  have h1 := eLpNorm_comp_rescale_le (j := j) (a := q * S) (b := S) (by linarith) (by linarith)
    (fun y => Real.exp (D * ‖y‖) • u 0 y) P
  have h0 : eLpNorm (fun y => Real.exp (D * ‖y‖) • u 0 y) 2
      (volume.restrict (rescale j (q * S) S '' P)) = eLpNorm (fun y => Real.exp (D * ‖y‖) • Ψ y) 2
      (volume.restrict (rescale j (q * S) S '' P)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h.zero] with y hy
    rw [hy]
  set ρ := 4 / 5 * (S * √(q ^ 2 + 1)) with hρ
  have hsq : √(q ^ 2 + 1) ^ 2 = q ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ √(q ^ 2 + 1) := Real.one_le_sqrt.2 (by nlinarith)
  have hs2 : √(q ^ 2 + 1) ≤ 2 * q := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hρ1 : 1 ≤ ρ := by nlinarith
  refine h1.trans (h0.trans_le ((eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)).trans
    ((h.bound_zero ρ hρ1).trans ?_)))
  · rintro _ ⟨x, hx, rfl⟩
    have h2 := norm_rescale_sq (j := j) (q * S) S x
    have r1 := hP.others_ge x hx
    have r2 := hP.others_le x hx
    have r3 := hP.pos_ge x hx
    have r4 := hP.pos_le x hx
    have e1 : ρ ^ 2 = (4 / 5) ^ 2 * S ^ 2 * (q ^ 2 + 1) := by
      rw [hρ, mul_pow, mul_pow, hsq]
      ring
    refine ⟨?_, ?_⟩
    · refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
      calc ρ ^ 2 = (q * S) ^ 2 * (4 / 5) ^ 2 + S ^ 2 * (4 / 5) ^ 2 := by rw [e1]; ring
        _ ≤ (q * S) ^ 2 * ‖others j x‖ ^ 2 + S ^ 2 * ‖pos x j‖ ^ 2 := by gcongr
        _ = _ := h2.symm
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
      calc _ = (q * S) ^ 2 * ‖others j x‖ ^ 2 + S ^ 2 * ‖pos x j‖ ^ 2 := h2
        _ ≤ (q * S) ^ 2 * (8 / 5) ^ 2 + S ^ 2 * (8 / 5) ^ 2 := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [mul_pow 2 ρ, e1]; ring
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : ρ ≤ 2 * (q * S) := by nlinarith
    have h3 : (2 * (q * S)) ^ (1 / 3 : ℝ) ≤ 2 * (q * S) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow two_pos.le (by linarith)]
      gcongr
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc C * ρ ^ (1 / 3 : ℝ) ≤ C * (2 * (q * S) ^ (1 / 3 : ℝ)) := by
          gcongr
          exact (Real.rpow_le_rpow (by linarith) h2 (by norm_num)).trans h3
      _ = _ := by ring

/-- The continued function on a patch at the scale `S`, multiplied by `e^{D S R}` with the complex
radius `R`. -/
def scaledWave (D : ℝ) (j : Fin n) (u : ℝ → Config n → ℂ) (S : ℝ) (κ : ℂ) (x : Config n) : ℂ :=
  Complex.exp (D * S * complexRadius (κ * ‖others j x‖) ‖pos x j‖) * atScale j u κ (S • x)

/-- The complex scales at which a patch at the scale `S` lies in the region of the continuation. -/
def scaleSet (C S : ℝ) : Set ℂ :=
  {κ | 2 * C < κ.re ∧ C * (1 + |(-κ.im / κ.re)|) ^ C < 4 / 5 * (κ.re * S)}

lemma isOpen_scaleSet (hC : 1 ≤ C) (S : ℝ) : IsOpen (scaleSet C S) := by
  have h1 : IsOpen {κ : ℂ | 2 * C < κ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : ContinuousOn (fun κ : ℂ => (4 / 5 * (κ.re * S)) -
      C * (1 + |(-κ.im / κ.re)|) ^ C) {κ : ℂ | 2 * C < κ.re} := by
    refine ContinuousOn.sub (by fun_prop) (continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_))
    · refine continuousOn_const.add (ContinuousOn.abs (ContinuousOn.div (by fun_prop)
        (by fun_prop) fun κ hκ => ?_))
      have : 2 * C < κ.re := hκ
      linarith
    · exact fun κ _ => .inl (by positivity)
  have h3 := h2.isOpen_inter_preimage h1 isOpen_Ioi (t := Ioi 0)
  convert h3 using 1
  ext κ
  simp [scaleSet]

lemma atScale_smul (κ : ℂ) (S : ℝ) (x : Config n) :
    atScale j u κ (S • x) = u (-κ.im / κ.re) (rescale j (κ.re * S) S x) := by
  rw [atScale, stretch_smul]

section Bounds

variable {S : ℝ} {κ : ℂ}

/-- The bound of the exponent in the complex radius. -/
lemma re_radius_le (hP : IsPatch j c P) (hκ : 4 ≤ ‖κ‖) (hκr : 0 < κ.re) {x : Config n}
    (hx : x ∈ P) : (complexRadius (κ * ‖others j x‖) ‖pos x j‖).re ≤
      κ.re * ‖others j x‖ + 13 * (κ.re / ‖κ‖ ^ 2) := by
  have r1 := hP.others_ge x hx
  have r4 := hP.pos_le x hx
  have r0 : 0 < ‖others j x‖ := by linarith
  have h1 : (κ * (‖others j x‖ : ℂ)).re = κ.re * ‖others j x‖ := by simp
  have h2 : ‖κ * (‖others j x‖ : ℂ)‖ = ‖κ‖ * ‖others j x‖ := by simp
  have h3 : 0 < (κ * (‖others j x‖ : ℂ)).re := by rw [h1]; positivity
  have h4 : ‖pos x j‖ ^ 2 ≤ (8 / 5) ^ 2 := by gcongr
  have h5 : (4 * (4 / 5)) ^ 2 ≤ (‖κ‖ * ‖others j x‖) ^ 2 := by gcongr
  refine (re_complexRadius_le h3 (by rw [h2]; linarith)).trans ?_
  rw [h1, h2]
  have hκ0 : 0 < ‖κ‖ := by linarith
  have h6 : 4 * ‖pos x j‖ ^ 2 * (κ.re * ‖others j x‖) / (‖κ‖ * ‖others j x‖) ^ 2 =
      4 * ‖pos x j‖ ^ 2 / ‖others j x‖ * (κ.re / ‖κ‖ ^ 2) := by
    field_simp
  rw [h6]
  gcongr
  rw [div_le_iff₀ r0]
  linarith

lemma continuousOn_radius (hP : IsPatch j c P) (S D : ℝ) :
    ContinuousOn (fun p : ℂ × Config n =>
      Complex.exp (D * S * complexRadius (p.1 * ‖others j p.2‖) ‖pos p.2 j‖))
      ({κ : ℂ | 0 < κ.re} ×ˢ P) := by
  refine ContinuousOn.cexp (continuousOn_const.mul fun p hp => ?_)
  have h0 := hP.others_ge p.2 hp.2
  have h1 : 0 < (p.1 * (‖others j p.2‖ : ℂ)).re := by
    have : 0 < p.1.re := hp.1
    rw [Complex.re_mul_ofReal]
    exact mul_pos this (by linarith)
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.comp (g := fun q : ℂ × ℝ => complexRadius q.1 q.2)
    (f := fun p : ℂ × Config n => (p.1 * (‖others j p.2‖ : ℂ), ‖pos p.2 j‖))
    (continuousAt_complexRadius h1) ?_
  have h2 : Continuous fun p : ℂ × Config n => ‖others j p.2‖ :=
    (continuous_others.comp continuous_snd).norm
  have h3 : Continuous fun p : ℂ × Config n => ‖pos p.2 j‖ :=
    ((continuous_pos j).comp continuous_snd).norm
  exact ((continuous_fst.mul (Complex.continuous_ofReal.comp h2)).prodMk h3).continuousAt

lemma IsFastContinuation.memLp_smul_atScale (h : IsFastContinuation mol D j c C Ψ u)
    (hP : IsPatch j c P) (hC : 1 ≤ C) (hS : 2 * C ≤ S) (hκ : κ ∈ scaleSet C S) :
    eLpNorm (fun x => Real.exp (D * (κ.re * S * ‖others j x‖)) • atScale j u κ (S • x)) 2
      (volume.restrict P) ≤ ENNReal.ofReal (Real.exp (C * (κ.re * S) ^ (1 / 3 : ℝ) +
        C * (1 + |(-κ.im / κ.re)|) ^ C)) := by
  simp only [atScale_smul]
  exact h.eLpNorm_rescale_le hP hC hS (by nlinarith [hκ.1]) hκ.2

lemma IsFastContinuation.eLpNorm_atScale_le (h : IsFastContinuation mol D j c C Ψ u) (hD : 0 < D)
    (hP : IsPatch j c P) (hC : 1 ≤ C) (hS : 2 * C ≤ S) (hκ : κ ∈ scaleSet C S) :
    eLpNorm (fun x => atScale j u κ (S • x)) 2 (volume.restrict P) ≤
      ENNReal.ofReal (Real.exp (C * (κ.re * S) ^ (1 / 3 : ℝ) +
        C * (1 + |(-κ.im / κ.re)|) ^ C)) := by
  have h1 := h.memLp_smul_atScale hP hC hS hκ
  have h2 : MemLp (fun x => Real.exp (D * (κ.re * S * ‖others j x‖)) • atScale j u κ (S • x)) 2
    (volume.restrict P) := h1.trans_lt ENNReal.ofReal_lt_top
  have h3 : Continuous fun x : Config n => Real.exp (-(D * (κ.re * S * ‖others j x‖))) := by
    have := (continuous_others (n := n) (j := j)).norm
    fun_prop
  have h4 := h3.aestronglyMeasurable (μ := volume.restrict P) |>.smul h2.aestronglyMeasurable
  refine (eLpNorm_mono (h4.congr (Eventually.of_forall fun x => ?_)) fun x => ?_).trans h1
  · simp only [Pi.smul_apply', smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    have : 0 < κ.re := by linarith [hκ.1]
    have : 0 < S := by linarith
    positivity

/-- The first bound of the scaled wave, without the maximum principle. -/
lemma IsFastContinuation.eLpNorm_scaledWave_le_of_mem (h : IsFastContinuation mol D j c C Ψ u)
    (hD : 0 < D) (hP : IsPatch j c P) (hC : 1 ≤ C) (hS : 2 * C ≤ S) (hκ : κ ∈ scaleSet C S)
    (hκ4 : 4 ≤ ‖κ‖) :
    eLpNorm (scaledWave D j u S κ) 2 (volume.restrict P) ≤
      ENNReal.ofReal (Real.exp (C * (κ.re * S) ^ (1 / 3 : ℝ) + C * (1 + |(-κ.im / κ.re)|) ^ C +
        13 * D * S * (κ.re / ‖κ‖ ^ 2))) := by
  have h1 := h.memLp_smul_atScale hP hC hS hκ
  have h2 : MemLp (fun x => atScale j u κ (S • x)) 2 (volume.restrict P) :=
    (h.eLpNorm_atScale_le hD hP hC hS hκ).trans_lt ENNReal.ofReal_lt_top
  have hκ0 : 0 < κ.re := by linarith [hκ.1]
  have hS0 : 0 < S := by linarith
  have hPm := hP.compact.measurableSet
  have h3 : AEStronglyMeasurable (fun x => Complex.exp (D * S *
      complexRadius (κ * ‖others j x‖) ‖pos x j‖)) (volume.restrict P) :=
    ((continuousOn_radius hP S D).comp (f := fun x => (κ, x)) (by fun_prop)
      fun x hx => ⟨hκ0, hx⟩).aestronglyMeasurable hPm
  have h4 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := Real.exp (13 * D * S * (κ.re / ‖κ‖ ^ 2)))
    (f := scaledWave D j u S κ)
    (g := fun x => Real.exp (D * (κ.re * S * ‖others j x‖)) • atScale j u κ (S • x))
    (h3.mul h2.aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem hPm] with x hx
      rw [scaledWave, norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
        ← Real.exp_add, Complex.norm_exp]
      gcongr
      have e1 : (D * S * complexRadius (κ * ‖others j x‖) ‖pos x j‖ : ℂ).re =
          D * S * (complexRadius (κ * ‖others j x‖) ‖pos x j‖).re := by
        rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
      rw [e1]
      calc _ ≤ D * S * (κ.re * ‖others j x‖ + 13 * (κ.re / ‖κ‖ ^ 2)) := by
            gcongr
            exact re_radius_le hP hκ4 hκ0 hx
        _ = _ := by ring) 2
  refine h4.trans ?_
  rw [Real.exp_add _ (13 * D * S * (κ.re / ‖κ‖ ^ 2)), mul_comm (Real.exp _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr

/-- Averages of the scaled wave are holomorphic. -/
lemma IsFastContinuation.differentiableOn_scaledWave (h : IsFastContinuation mol D j c C Ψ u)
    (hD : 0 < D) (hP : IsPatch j c P) (hC : 1 ≤ C) (hS : 2 * C ≤ S) {B : ℂ → Config n → ℂ}
    (hB : ContinuousOn (fun p : ℂ × Config n => B p.1 p.2) (scaleSet C S ×ˢ P))
    (hBd : ∀ x ∈ P, DifferentiableOn ℂ (fun κ => B κ x) (scaleSet C S)) {b : Config n → ℂ}
    (hb : MemLp b 2 volume) (hbP : Function.support b ⊆ P) :
    DifferentiableOn ℂ (fun κ => ∫ x, b x * (B κ x * atScale j u κ (S • x))) (scaleSet C S) := by
  have hS0 : 0 < S := by linarith
  refine differentiableOn_average_mul hP.compact hP.compact.measurableSet (isOpen_scaleSet hC S)
    (fun κ hκ => ?_) (fun b hb hbP => ?_) hB hBd hb hbP
  · set m : ℂ → ℝ := fun κ => Real.exp (C * (κ.re * S) ^ (1 / 3 : ℝ) +
      C * (1 + |(-κ.im / κ.re)|) ^ C) with hm
    have hκ0 : 0 < κ.re := by linarith [hκ.1]
    have h1 : ContinuousAt m κ := by
      refine ContinuousAt.rexp (ContinuousAt.add (continuousAt_const.mul
        (ContinuousAt.rpow_const (by fun_prop) (.inl (by positivity))))
        (continuousAt_const.mul (ContinuousAt.rpow_const ?_ (.inl (by positivity)))))
      exact continuousAt_const.add (ContinuousAt.abs (ContinuousAt.div (by fun_prop) (by fun_prop)
        hκ0.ne'))
    refine ⟨m κ + 1, ?_⟩
    filter_upwards [h1.eventually_lt_const (lt_add_one (m κ)),
      (isOpen_scaleSet hC S).mem_nhds hκ] with κ' h2 h3
    exact (h.eLpNorm_atScale_le hD hP hC hS h3).trans (ENNReal.ofReal_le_ofReal h2.le)
  · have h1 := h.holomorphic ((fun x => S • x) '' P) (scaleSet C S) (fun y => b (S⁻¹ • y))
      (hP.compact.image (by fun_prop)) (isOpen_scaleSet hC S) (fun κ hκ => ⟨by linarith [hκ.1], ?_⟩)
      ?_ ?_
    · have h2 : ∀ κ, ∫ x, b x * atScale j u κ (S • x) =
          ((|(S ^ Module.finrank ℝ (Config n))⁻¹| : ℝ) : ℂ) *
            ∫ y, b (S⁻¹ • y) * atScale j u κ y := fun κ => by
        have h3 := Measure.integral_comp_smul (volume : Measure (Config n))
          (fun y => b (S⁻¹ • y) * atScale j u κ y) S
        simp only [inv_smul_smul₀ hS0.ne'] at h3
        rw [h3, Complex.real_smul]
      simp only [h2]
      exact h1.const_mul _
    · rintro _ ⟨x, hx, rfl⟩
      rw [stretch_smul]
      exact hP.rescale_mem hC hS (by nlinarith [hκ.1]) hκ.2 hx
    · have h3 := memLp_comp_rescale (j := j) (inv_ne_zero hS0.ne') (inv_ne_zero hS0.ne') hb
      simpa only [rescale_same] using h3
    · intro y hy
      exact ⟨S⁻¹ • y, hbP hy, smul_inv_smul₀ hS0.ne' y⟩

/-- The sector in which a patch at the scale `S` lies in the region of the continuation. -/
lemma mem_scaleSet_of_sector (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS2 : (2 / ε) ^ C ≤ S) (hκ : 4 * C / ε ≤ ‖κ‖) (hκr : ε * ‖κ‖ ≤ κ.re) :
    κ ∈ scaleSet C S ∧ 4 ≤ ‖κ‖ ∧ (1 + |(-κ.im / κ.re)|) ^ C ≤ (2 / ε) ^ C := by
  have h1 : 4 * C ≤ ε * ‖κ‖ := by
    rw [div_le_iff₀ hε] at hκ
    linarith
  have h2 : 4 * C ≤ κ.re := h1.trans hκr
  have hκ0 : 0 < κ.re := by linarith
  have h3 : 1 + |(-κ.im / κ.re)| ≤ 2 / ε := by
    have h4 : |(-κ.im / κ.re)| ≤ 1 / ε := by
      rw [abs_div, abs_neg, abs_of_pos hκ0, div_le_div_iff₀ hκ0 hε]
      nlinarith [Complex.abs_im_le_norm κ]
    have h5 : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    calc _ ≤ 1 / ε + 1 / ε := add_le_add h5 h4
      _ = 2 / ε := by ring
  have h4 : (1 + |(-κ.im / κ.re)|) ^ C ≤ (2 / ε) ^ C :=
    Real.rpow_le_rpow (by positivity) h3 (by linarith)
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS2
  refine ⟨⟨by linarith, ?_⟩, ?_, h4⟩
  · calc C * (1 + |(-κ.im / κ.re)|) ^ C ≤ C * S := by
          gcongr
          exact h4.trans hS2
      _ < 4 / 5 * (4 * C * S) := by nlinarith [mul_pos (by linarith : 0 < C) hS0]
      _ ≤ 4 / 5 * (κ.re * S) := by gcongr
  · nlinarith [norm_nonneg κ]

/-- **The bound in the sector.** Close to the imaginary axis the bound contains the factor
`Re κ / |κ|` or a power of the opening `ε` of the sector. -/
theorem IsFastContinuation.eLpNorm_scaledWave_le (h : IsFastContinuation mol D j c C Ψ u)
    (hD : 0 < D) (hP : IsPatch j c P) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : 2 * C ≤ S) (hS2 : (2 / ε) ^ C ≤ S) (hκ : 4 * C / ε ≤ ‖κ‖) (hκr : ε * ‖κ‖ ≤ κ.re) :
    eLpNorm (scaledWave D j u S κ) 2 (volume.restrict P) ≤ ENNReal.ofReal (Real.exp (
      2 * (2 * C * S ^ (1 / 3 : ℝ)) * (κ.re / ‖κ‖) * ‖κ‖ ^ (1 / 3 : ℝ) +
      2 * (C * (ε * S) ^ (1 / 3 : ℝ)) * ‖κ‖ ^ (1 / 3 : ℝ) + C * (2 / ε) ^ C +
      2 * (13 * D * S * ε) * ‖κ‖ ^ (-1 : ℝ) +
      4 * ((2 * C + 13 * D) * (4 * C / ε * S)) * (‖κ‖ / (4 * C / ε)) ^ (-(3 / 2) : ℝ))) := by
  have hS0 : 0 < S := by linarith
  have hq₀ : 0 < 4 * C / ε := by positivity
  have hPm := hP.compact.measurableSet
  -- The first bound, on the whole sector.
  have hgen : ∀ z : ℂ, 4 * C / ε ≤ ‖z‖ → ε * ‖z‖ ≤ z.re →
      eLpNorm (scaledWave D j u S z) 2 (volume.restrict P) ≤ ENNReal.ofReal (Real.exp (
        C * (z.re * S) ^ (1 / 3 : ℝ) + C * (2 / ε) ^ C + 13 * D * S * (z.re / ‖z‖ ^ 2))) := by
    intro z hz hzr
    obtain ⟨h1, h2, h3⟩ := mem_scaleSet_of_sector hC hε hε1 hS2 hz hzr
    refine (h.eLpNorm_scaledWave_le_of_mem hD hP hC hS h1 h2).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    gcongr
  have hcube : ∀ x : ℝ, 1 ≤ x → x ^ (1 / 3 : ℝ) ≤ x := fun x hx => by
    calc x ^ (1 / 3 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hrad : ∀ z : ℂ, 4 * C / ε ≤ ‖z‖ → ε * ‖z‖ ≤ z.re → C * (z.re * S) ^ (1 / 3 : ℝ) +
      C * (2 / ε) ^ C + 13 * D * S * (z.re / ‖z‖ ^ 2) ≤ (2 * C + 13 * D) * (‖z‖ * S) := by
    intro z hz hzr
    obtain ⟨h1, h2, -⟩ := mem_scaleSet_of_sector hC hε hε1 hS2 hz hzr
    have h3 := Complex.re_le_norm z
    have h4 : 0 < z.re := by linarith [h1.1]
    have h5 : (z.re * S) ^ (1 / 3 : ℝ) ≤ ‖z‖ * S :=
      (hcube _ (by nlinarith [h1.1])).trans (by gcongr)
    have h6 : (2 / ε) ^ C ≤ ‖z‖ * S := hS2.trans (by nlinarith)
    have h7 : z.re / ‖z‖ ^ 2 ≤ ‖z‖ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos (by linarith : 0 < ‖z‖) 2]
    calc _ ≤ C * (‖z‖ * S) + C * (‖z‖ * S) + 13 * D * S * ‖z‖ := by gcongr
      _ = _ := by ring
  have hH : MemLp (scaledWave D j u S κ) 2 (volume.restrict P) :=
    (hgen κ hκ hκr).trans_lt ENNReal.ofReal_lt_top
  refine eLpNorm_le_of_average_le hPm hH fun b hb hbP hb1 => ?_
  have hO : ∀ z : ℂ, 4 * C / ε ≤ ‖z‖ → ε * ‖z‖ ≤ z.re →
      DifferentiableAt ℂ (fun κ => ∫ x, b x * scaledWave D j u S κ x) z := fun z hz hzr => by
    have hsub : ∀ z ∈ scaleSet C S, 0 < z.re := fun z hz => by linarith [hz.1]
    refine (h.differentiableOn_scaledWave hD hP hC hS
      ((continuousOn_radius hP S D).mono (prod_mono hsub subset_rfl)) (fun x hx z hz => ?_)
      hb hbP).differentiableAt ((isOpen_scaleSet hC S).mem_nhds
        (mem_scaleSet_of_sector hC hε hε1 hS2 hz hzr).1)
    have h0 : 0 < (z * (‖others j x‖ : ℂ)).re := by
      rw [Complex.re_mul_ofReal]
      exact mul_pos (hsub z hz) (by linarith [hP.others_ge x hx])
    exact ((((differentiableAt_complexRadius ‖pos x j‖ h0).comp z (f := fun κ : ℂ =>
      κ * (‖others j x‖ : ℂ)) (by fun_prop)).const_mul _).cexp).differentiableWithinAt
  have hav : ∀ z : ℂ, ∀ A : ℝ, eLpNorm (scaledWave D j u S z) 2 (volume.restrict P) ≤
      ENNReal.ofReal (Real.exp A) → ‖∫ x, b x * scaledWave D j u S z x‖ ≤ Real.exp A :=
    fun z A hA => norm_average_le (Real.exp_pos A).le hA hb hbP hb1
  refine norm_le_of_two_sectors (h := fun κ => ∫ x, b x * scaledWave D j u S κ x)
    (A₆ := (2 * C + 13 * D) * S) hε hq₀ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hO ?_ ?_ ?_ ?_ hκ hκr
  · -- The real axis.
    intro z hz hzi hzr
    obtain ⟨h1, h2, -⟩ := mem_scaleSet_of_sector hC hε hε1 hS2 hz hzr
    have hz0 : 0 < z.re := by linarith [h1.1]
    have hzz : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzi])
    have hzn : ‖z‖ = z.re := by
      rw [hzz, Complex.norm_real, Real.norm_of_nonneg hz0.le, Complex.ofReal_re]
    refine hav z _ ?_
    have h3 := h.eLpNorm_rescale_zero_le hP hC (q := z.re) (S := S) (by linarith)
      (by linarith [h1.1])
    have h4 : 2 * C * S ^ (1 / 3 : ℝ) * ‖z‖ ^ (1 / 3 : ℝ) =
        2 * C * (z.re * S) ^ (1 / 3 : ℝ) := by
      rw [hzn, Real.mul_rpow hz0.le hS0.le]
      ring
    rw [h4]
    refine (le_of_eq (eLpNorm_congr_norm_ae
      (MemLp.aestronglyMeasurable ((hgen z hz hzr).trans_lt ENNReal.ofReal_lt_top))
      (MemLp.aestronglyMeasurable (h3.trans_lt ENNReal.ofReal_lt_top)) ?_)).trans h3
    filter_upwards [ae_restrict_mem hPm] with x hx
    have h5 : 0 < z.re * ‖others j x‖ := mul_pos hz0 (by linarith [hP.others_ge x hx])
    have h6 : S * √((z.re * ‖others j x‖) ^ 2 + ‖pos x j‖ ^ 2) = ‖rescale j (z.re * S) S x‖ := by
      refine (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_rescale_sq]
      ring
    have h7 : (z * (‖others j x‖ : ℂ)) = ((z.re * ‖others j x‖ : ℝ) : ℂ) := by
      conv_lhs => rw [hzz]
      push_cast
      rfl
    have h8 : scaledWave D j u S z x = (Real.exp (D * ‖rescale j (z.re * S) S x‖) : ℂ) *
        u 0 (rescale j (z.re * S) S x) := by
      rw [scaledWave, atScale_smul, hzi, neg_zero, zero_div, h7, complexRadius_ofReal h5, ← h6]
      push_cast
      ring_nf
    rw [h8, norm_mul, norm_smul, Complex.norm_real]
  · -- The ray.
    intro z hz hzr
    obtain ⟨h1, h2, -⟩ := mem_scaleSet_of_sector hC hε hε1 hS2 hz hzr.le
    refine hav z _ ((hgen z hz hzr.le).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    have hz0 : 0 < ‖z‖ := by linarith
    have e1 : (z.re * S) ^ (1 / 3 : ℝ) = (ε * S) ^ (1 / 3 : ℝ) * ‖z‖ ^ (1 / 3 : ℝ) := by
      rw [← hzr, ← Real.mul_rpow (by positivity) hz0.le]
      congr 1
      ring
    have e2 : z.re / ‖z‖ ^ 2 = ε * ‖z‖ ^ (-1 : ℝ) := by
      rw [← hzr, Real.rpow_neg_one]
      field_simp
    rw [e1, e2]
    refine le_of_eq ?_
    ring
  · -- The inner arc.
    intro z hz hzr
    refine hav z _ ((hgen z hz.ge hzr).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    rw [← hz]
    exact hrad z hz.ge hzr
  · intro z hz hzr
    refine hav z _ ((hgen z hz hzr).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    refine (hrad z hz hzr).trans_eq ?_
    ring

end Bounds

/-- **The bound close to the imaginary axis.** For `|κ|` large, `Re κ / |κ| ≥ |κ|^{-ν}` and
`S ≥ |κ|²`, the exponent has the factor `Re κ / |κ|`, and its part of order `S / |κ|` is as small as
we like. The patch lies in the region of the continuation there. -/
theorem IsFastContinuation.exists_scaledWave_bound (h : IsFastContinuation mol D j c C Ψ u)
    (hD : 0 < D) (hP : IsPatch j c P) (hC : 1 ≤ C) : ∃ ν ∈ Ioc (0 : ℝ) (1 / 50), ∀ δ > 0, ∃ q₁ ≥ 1,
    ∀ (S : ℝ) (κ : ℂ), q₁ ≤ ‖κ‖ → ‖κ‖ ^ (-ν) ≤ κ.re / ‖κ‖ → ‖κ‖ ^ 2 ≤ S → κ ∈ scaleSet C S ∧
      eLpNorm (scaledWave D j u S κ) 2 (volume.restrict P) ≤ ENNReal.ofReal (Real.exp (
        κ.re / ‖κ‖ * (6 * C * (‖κ‖ * S) ^ (1 / 3 : ℝ) + δ * (S / ‖κ‖)))) := by
  have hC0 : 0 < C := by linarith
  set ν : ℝ := 1 / (50 * C) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν * C = 1 / 50 := by rw [hν]; field_simp
  have hν2 : ν ≤ 1 / 50 := by nlinarith
  refine ⟨ν, ⟨hν0, hν2⟩, fun δ hδ => ?_⟩
  -- Powers of negative order are small.
  have hsm : ∀ s : ℝ, 0 < s → ∀ A η : ℝ, 0 < η → ∀ᶠ q : ℝ in atTop, A * q ^ (-s) ≤ η := by
    intro s hs A η hη
    have h1 := (tendsto_rpow_neg_atTop hs).const_mul A
    rw [mul_zero] at h1
    exact h1.eventually_le_const hη
  set A₅ := 4 * (2 * C + 13 * D) * (4 * C) ^ (5 / 2 : ℝ) with hA₅
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1 ((hsm (1 - 5 * (ν * C)) (by rw [hν1]; norm_num)
    (C * 2 ^ C) (δ / 3) (by positivity)).and
    ((hsm (3 * ν) (by positivity) (26 * D) (δ / 3) (by positivity)).and
    ((hsm (1 / 2 - 11 * ν) (by linarith) A₅ (δ / 3) (by positivity)).and
    ((hsm (1 - 4 * ν) (by linarith) (4 * C) 1 one_pos).and
    ((hsm (2 - 4 * (ν * C)) (by rw [hν1]; norm_num) (2 ^ C) 1 one_pos).and
      (eventually_ge_atTop (2 * C)))))))
  refine ⟨max q₁ 1, le_max_right _ _, fun S κ hκ hv hS => ?_⟩
  set q := ‖κ‖ with hq
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hq₁ q ((le_max_left _ _).trans hκ)
  have hq1 : 1 ≤ q := (le_max_right _ _).trans hκ
  have hq0 : 0 < q := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hSq : q ≤ S / q := by rw [le_div_iff₀ hq0]; nlinarith
  set v := κ.re / q with hvd
  have hv0 : 0 < v := (Real.rpow_pos_of_pos hq0 _).trans_le hv
  have hre : κ.re = v * q := by rw [hvd]; field_simp
  set ε := q ^ (-(4 * ν)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hq0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hinv : ∀ A : ℝ, A / ε = A * q ^ (4 * ν) := fun A => by
    rw [hε, Real.rpow_neg hq0.le, div_inv_eq_mul]
  have hεv : ε ≤ v := (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)).trans hv
  -- One power times `q ^ s` in the form of the smallness conditions.
  have hmul : ∀ s t : ℝ, q ^ s * q ^ t = q ^ (s + t) := fun s t => (Real.rpow_add hq0 s t).symm
  have hpC : (2 / ε) ^ C = 2 ^ C * q ^ (4 * (ν * C)) := by
    rw [hinv, Real.mul_rpow two_pos.le (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le]
    ring_nf
  have hcond1 : 4 * C / ε ≤ q := by
    calc 4 * C / ε = 4 * C * q ^ (-(1 - 4 * ν)) * q := by
          rw [hinv, mul_assoc (4 * C), ← Real.rpow_add_one hq0.ne']
          ring_nf
      _ ≤ 1 * q := by gcongr
      _ = q := one_mul q
  have hcond2 : (2 / ε) ^ C ≤ S := by
    refine le_trans ?_ hS
    calc (2 / ε) ^ C = 2 ^ C * q ^ (-(2 - 4 * (ν * C))) * q ^ (2 : ℝ) := by
          rw [hpC, mul_assoc, hmul]
          ring_nf
      _ ≤ 1 * q ^ (2 : ℝ) := by gcongr
      _ = q ^ 2 := by rw [one_mul, Real.rpow_two]
  have hmain := h.eLpNorm_scaledWave_le hD hP hC hε0 hε1 (S := S) (κ := κ) (by nlinarith) hcond2
    hcond1 (by rw [hre]; gcongr)
  refine ⟨(mem_scaleSet_of_sector hC hε0 hε1 hcond2 hcond1 (by rw [hre]; gcongr)).1,
    hmain.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))⟩
  have hvS : q ^ (-ν) * (S / q) ≤ v * (S / q) := by gcongr
  have t0 : (q * S) ^ (1 / 3 : ℝ) = S ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ) := by
    rw [mul_comm, Real.mul_rpow hS0.le hq0.le]
  have t2 : 2 * (C * (ε * S) ^ (1 / 3 : ℝ)) * q ^ (1 / 3 : ℝ) ≤
      2 * C * v * (S ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) := by
    have e1 : ε ^ (1 / 3 : ℝ) ≤ v := by
      refine le_trans ?_ hv
      rw [hε, ← Real.rpow_mul hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    rw [Real.mul_rpow hε0.le hS0.le]
    calc _ = 2 * C * ε ^ (1 / 3 : ℝ) * (S ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have t3 : C * (2 / ε) ^ C ≤ δ / 3 * (v * (S / q)) := by
    calc C * (2 / ε) ^ C ≤ C * 2 ^ C * q ^ (-(1 - 5 * (ν * C))) * (q ^ (-ν) * q) := by
          rw [hpC, ← Real.rpow_add_one hq0.ne', mul_assoc _ (q ^ _) (q ^ _), hmul, mul_assoc]
          gcongr ?_ * (?_ * ?_)
          refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
          nlinarith
      _ ≤ δ / 3 * (q ^ (-ν) * (S / q)) := by gcongr
      _ ≤ _ := by gcongr
  have t4 : 2 * (13 * D * S * ε) * q ^ (-1 : ℝ) ≤ δ / 3 * (v * (S / q)) := by
    calc _ = 26 * D * q ^ (-(3 * ν)) * (q ^ (-ν) * (S / q)) := by
          have e1 : ε = q ^ (-(3 * ν)) * q ^ (-ν) := by
            rw [hmul, hε]
            ring_nf
          rw [e1, Real.rpow_neg_one]
          ring
      _ ≤ δ / 3 * (q ^ (-ν) * (S / q)) := by gcongr
      _ ≤ _ := by gcongr
  have t5 : 4 * ((2 * C + 13 * D) * (4 * C / ε * S)) * (q / (4 * C / ε)) ^ (-(3 / 2) : ℝ) ≤
      δ / 3 * (v * (S / q)) := by
    have hq₀ : 0 < 4 * C / ε := by positivity
    calc _ = A₅ * q ^ (-(1 / 2 - 11 * ν)) * (q ^ (-ν) * (S / q)) := by
          have e1 : 4 * C / ε * (q / (4 * C / ε)) ^ (-(3 / 2) : ℝ) =
              (4 * C / ε) ^ (5 / 2 : ℝ) * q ^ (-(3 / 2) : ℝ) := by
            rw [Real.div_rpow hq0.le hq₀.le, Real.rpow_neg hq₀.le, div_inv_eq_mul,
              show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add_one hq₀.ne']
            ring
          have e2 : (4 * C / ε) ^ (5 / 2 : ℝ) = (4 * C) ^ (5 / 2 : ℝ) * q ^ (10 * ν) := by
            rw [hinv, Real.mul_rpow (by positivity) (Real.rpow_nonneg hq0.le _),
              ← Real.rpow_mul hq0.le]
            ring_nf
          have e3 : q ^ (10 * ν) * q ^ (-(3 / 2) : ℝ) =
              q ^ (-(1 / 2 - 11 * ν)) * q ^ (-ν) * q⁻¹ := by
            rw [← Real.rpow_neg_one, hmul, hmul, hmul]
            ring_nf
          calc _ = 4 * (2 * C + 13 * D) * S *
                (4 * C / ε * (q / (4 * C / ε)) ^ (-(3 / 2) : ℝ)) := by ring
            _ = 4 * (2 * C + 13 * D) * S * ((4 * C) ^ (5 / 2 : ℝ) *
                (q ^ (10 * ν) * q ^ (-(3 / 2) : ℝ))) := by rw [e1, e2]; ring
            _ = _ := by rw [e3, hA₅]; ring
      _ ≤ δ / 3 * (q ^ (-ν) * (S / q)) := by gcongr
      _ ≤ _ := by gcongr
  rw [t0]
  calc _ ≤ 2 * (2 * C * S ^ (1 / 3 : ℝ)) * v * q ^ (1 / 3 : ℝ) +
        2 * C * v * (S ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) + δ / 3 * (v * (S / q)) +
        δ / 3 * (v * (S / q)) + δ / 3 * (v * (S / q)) := by gcongr
    _ = _ := by ring

end MolecularGround
