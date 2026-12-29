module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Fractional.GroundStateTransform
public import MolecularGround.Analysis.Products

/-! The final reciprocal cutoff estimate at a fixed geometry and mixture. -/

open Filter MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def mass (f : R3 → ℝ) : ℝ := ∫ x, f x ^ 2

def directionalEnergy (q : Fin 3 → R3 → ℝ) : ℝ := ∫ x, ∑ i, q i x ^ 2

def kinetic (f : R3 → ℝ) : ℝ := directionalEnergy (fun i x => partialDeriv i f x)

private lemma integral_kinetic (f : R3 → ℝ) (hf : IsTest f) :
    Integrable (fun x => ∑ i, partialDeriv i f x ^ 2) := by
  exact integrable_finsetSum _ fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_partialDeriv_sq i

private lemma integral_mass (f : R3 → ℝ) (hf : IsTest f) :
    Integrable (fun x => f x ^ 2) := by
  have hcont : Continuous (fun x => f x ^ 2) := hf.smooth.continuous.pow 2
  exact hcont.integrable_of_hasCompactSupport
    (hf.compact.comp_left (g := fun y : ℝ => y ^ 2) (by simp))

/-- The complex absolute form bound applies to any real compact smooth cutoff. -/
theorem realCutoffBound {v : R3 → ℝ} (hv : InInfinitesimalClass v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → ℝ, IsTest f →
      Integrable (fun x => |v x| * f x ^ 2) ∧
        (∫ x, v x * f x ^ 2) ≤ (1 / 2 : ℝ) * kinetic f + C * mass f := by
  obtain ⟨C, hC⟩ := hv.2 (1 / 2 : ℝ) (by norm_num)
  refine ⟨max C 0, le_max_right _ _, fun f hf => ?_⟩
  let fc := fun x => (f x : ℂ)
  have hc : IsTest fc := hf.clm Complex.ofRealCLM
  have hg (i : Fin 3) (x : R3) : partialDeriv i fc x = ((partialDeriv i f x : ℝ) : ℂ) :=
    partialDeriv_clm Complex.ofRealCLM (hf.smooth.differentiable (by simp) x) i
  have hbd := hC fc _ hc.hasH1Gradient
  change Integrable (fun x => |v x| * ‖(f x : ℂ)‖ ^ 2) ∧
    (∫ x, |v x| * ‖(f x : ℂ)‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x, ∑ i, ‖partialDeriv i fc x‖ ^ 2) +
        C * ∫ x, ‖(f x : ℂ)‖ ^ 2 at hbd
  simp only [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbd
  refine ⟨hbd.1, ?_⟩
  have hi : Integrable (fun x => v x * f x ^ 2) := by
    apply hbd.1.mono'
    · exact hv.1.mul (hf.smooth.continuous.pow 2).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs, le_refl]
  have hle := integral_mono hi hbd.1 fun x =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hm : 0 ≤ mass f := integral_nonneg fun _ => sq_nonneg _
  exact hle.trans (hbd.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)))

/-- The coefficient on the weighted quotient square is strictly below one half. -/
theorem derivative_sq_le {b z x u ℓ q L χ : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hL : 0 ≤ L) (hℓ : |ℓ| ≤ L)
    (h : (1 + z) * x = b * u + z * χ * ℓ + z * q) :
    x ^ 2 ≤ 6 * u ^ 2 + 6 * (L * χ) ^ 2 + (3 / 8 : ℝ) * q ^ 2 := by
  have hd : 0 < 1 + z := by linarith
  have hx : |x| ≤ |u| + L * |χ| + (1 / 2 : ℝ) * |q| := by
    have hAbs := congrArg abs h
    rw [abs_mul, abs_of_nonneg hd.le] at hAbs
    have hp : |x| * (1 + z) ≤ (|u| + L * |χ| + (1 / 2 : ℝ) * |q|) * (1 + z) := calc
      |x| * (1 + z) = |b * u + z * χ * ℓ + z * q| := by
        rw [mul_comm |x| (1 + z), hAbs]
      _ ≤ |b * u| + |z * χ * ℓ| + |z * q| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (|u| + L * |χ| + (1 / 2 : ℝ) * |q|) * (1 + z) := by
        simp only [abs_mul, abs_of_nonneg hb₀, abs_of_nonneg hz₀]
        have hu : b * |u| ≤ |u| * (1 + z) := by
          rw [mul_comm b]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        have hχ : z * |χ| * |ℓ| ≤ (L * |χ|) * (1 + z) := by
          calc
            _ ≤ z * |χ| * L := mul_le_mul_of_nonneg_left hℓ (by positivity)
            _ = (L * |χ|) * z := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hq : z * |q| ≤ (1 / 2 * |q|) * (1 + z) := by
          rw [show (1 / 2 * |q|) * (1 + z) = |q| * ((1 + z) / 2) by ring, mul_comm z]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add hu hχ) hq
    exact (mul_le_mul_iff_left₀ hd).mp hp
  have hxs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hcs : (|u| + L * |χ| + (1 / 2 : ℝ) * |q|) ^ 2 ≤
      6 * |u| ^ 2 + 6 * (L * |χ|) ^ 2 + (3 / 8 : ℝ) * |q| ^ 2 := by
    nlinarith [sq_nonneg (|u| + L * |χ| - |q| / 4), sq_nonneg (|u| - L * |χ|)]
  rw [sq_abs] at hxs
  simpa only [mul_pow, sq_abs] using hxs.trans hcs

/-- Differentiating the reciprocal weight and replacing the orbital derivative
by the weighted quotient derivative gives the pointwise relation. -/
theorem reciprocal_derivative
    {a h θ da dh dθ : ℝ} (ha : 0 < a) (hh : 0 < h) :
    let b := a / (a + h)
    let z := 1 - b
    let χ := θ * b
    let dχ := dθ * b + θ * ((da * (a + h) - a * (da + dh)) / (a + h) ^ 2)
    let q := dχ - χ * (dh / h)
    0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧
      (1 + z) * dχ = b * dθ + z * χ * (da / a) + z * q := by
  have hah : 0 < a + h := add_pos ha hh
  have hb₀ : 0 ≤ a / (a + h) := div_nonneg ha.le hah.le
  have hb₁ : a / (a + h) ≤ 1 := (div_le_one hah).2 (le_add_of_nonneg_right hh.le)
  dsimp only
  refine ⟨hb₀, hb₁, sub_nonneg.mpr hb₁, sub_le_self _ hb₀, ?_⟩
  field_simp [ha.ne', hh.ne', hah.ne']
  ring

/-- A zero-energy orbital need only be nonzero on the test's support.
Admissibility of the reciprocal test is a local hypothesis. -/
theorem localZeroEnergy {v h f : R3 → ℝ} {dh : Fin 3 → R3 → ℝ}
    (hv : LocallyIntegrable v volume) (hsol : IsOrbitalSolution v h dh 0) (hf : IsTest f)
    (hpos : ∀ᵐ x : R3, x ∈ tsupport f → h x ≠ 0)
    (htest : IsLocalH1 Set.univ
      (fun x => f x * (f x * (h x)⁻¹))
      (fun i x => f x * quotientGradient h dh f (fun j y => partialDeriv j f y) i x +
        partialDeriv i f x * (f x * (h x)⁻¹))) :
    let q := fun i x => h x * quotientGradient h dh f (fun j y => partialDeriv j f y) i x
    Integrable (fun x => ∑ i, q i x ^ 2) ∧
      directionalEnergy q = kinetic f + 2 * ∫ x, v x * f x ^ 2 := by
  let df := fun i x => partialDeriv i f x
  let q := fun i x => h x * quotientGradient h dh f df i x
  let a := fun x => f x * (f x * (h x)⁻¹)
  let da := fun i x => f x * quotientGradient h dh f df i x + df i x * (f x * (h x)⁻¹)
  have ha : HasCompactSupport a := hf.compact.mul_right
  have hf' := IsLocalH1.of_contDiff (Ω := Set.univ) hf.smooth
  obtain ⟨hia, hza⟩ := integral_formDensity hv 0 htest ha hsol.isLocalH1
  have hweak := hsol.equation a da htest ha
  rw [hweak, sub_self] at hza
  have hiff : (fun x => formDensity v 0 f df f df x - formDensity v 0 a da h dh x) =ᵐ[volume]
      fun x => (1 / 2 : ℝ) * ∑ i, q i x ^ 2 := by
    refine hpos.mono fun x hx => ?_
    by_cases hxs : x ∈ tsupport f
    · dsimp only [formDensity, a, da, q, quotientGradient]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      field_simp [hx hxs]
      ring
    · have hfz := image_eq_zero_of_notMem_tsupport hxs
      have hdfz (i : Fin 3) : df i x = 0 := partialDeriv_eq_zero_of_notMem_tsupport hxs i
      simp only [formDensity, a, da, q, quotientGradient, hfz, hdfz, zero_mul, add_zero,
        Finset.sum_const_zero, sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
  obtain ⟨hif, hvf⟩ := integral_formDensity hv 0 hf' hf.compact hf'
  have hq := (hif.sub hia).congr hiff
  have hq' := hq.const_mul 2
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hq'
  · have heq := integral_congr_ae hiff
    rw [integral_sub hif hia, hza, sub_zero, integral_const_mul, hvf] at heq
    simp only [zero_mul, sub_zero, ← sq] at heq
    change (∫ x, ∑ i, q i x ^ 2) =
      (∫ x, ∑ i, partialDeriv i f x ^ 2) + 2 * ∫ x, v x * f x ^ 2
    linarith only [heq]

private lemma partialDeriv_inv_at {f : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) (i : Fin 3) :
    partialDeriv i (fun y => (f y)⁻¹) x = -(f x ^ 2)⁻¹ * partialDeriv i f x := by
  have hInv := (hasFDerivAt_inv (𝕜 := ℝ) hx).comp x hf.hasFDerivAt
  change HasFDerivAt (fun y : R3 => (f y)⁻¹) _ x at hInv
  unfold partialDeriv
  rw [hInv.fderiv]
  simp [ContinuousLinearMap.comp_apply, mul_comm]

/-- A reciprocal orbital test is admissible if the cutoff is supported in
a smooth patch where the orbital is bounded away from zero on compacts. -/
theorem localZeroEnergy_smooth {v h f : R3 → ℝ} {dh : Fin 3 → R3 → ℝ} {Ω : Set R3}
    (hv : LocallyIntegrable v volume) (hsol : IsOrbitalSolution v h dh 0)
    (hΩ : IsOpen Ω) (hf : IsTest f) (hs : tsupport f ⊆ Ω)
    (hh : ContDiffOn ℝ ∞ h Ω) (hn : ∀ x ∈ Ω, h x ≠ 0)
    (hder : ∀ i, ∀ᵐ x, x ∈ Ω → dh i x = partialDeriv i h x) :
    let q := fun i x => h x * quotientGradient h dh f (fun j y => partialDeriv j f y) i x
    Integrable (fun x => ∑ i, q i x ^ 2) ∧
      directionalEnergy q = kinetic f + 2 * ∫ x, v x * f x ^ 2 := by
  let a := fun x => f x * (f x * (h x)⁻¹)
  let da := fun i x => f x * quotientGradient h dh f (fun j y => partialDeriv j f y) i x +
    partialDeriv i f x * (f x * (h x)⁻¹)
  have ha : ContDiff ℝ ∞ a := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport f
    · exact hf.smooth.contDiffAt.mul (hf.smooth.contDiffAt.mul
        ((hh.contDiffAt (hΩ.mem_nhds (hs hx))).inv (hn x (hs hx))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      simp [a, image_eq_zero_of_notMem_tsupport hy]
  refine localZeroEnergy hv hsol hf (ae_of_all _ fun x hx => hn x (hs hx)) ?_
  change IsLocalH1 Set.univ a da
  apply (IsLocalH1.of_contDiff (Ω := Set.univ) ha).congr EventuallyEq.rfl
  intro i
  filter_upwards [hder i] with x hx
  by_cases hsx : x ∈ tsupport f
  · have hfD := hf.smooth.differentiable (by simp) x
    have hhD := (hh.contDiffAt (hΩ.mem_nhds (hs hsx))).differentiableAt (by simp)
    have hne := hn x (hs hsx)
    have hiD := (hhD.inv hne : DifferentiableAt ℝ (fun y => (h y)⁻¹) x)
    have hmD : DifferentiableAt ℝ (fun y => f y * (h y)⁻¹) x := hfD.mul hiD
    have hInner : partialDeriv i (fun y => f y * (h y)⁻¹) x =
        f x * partialDeriv i (fun y => (h y)⁻¹) x +
          partialDeriv i f x * (h x)⁻¹ := partialDeriv_mul hfD hiD i
    dsimp only [a, da, quotientGradient]
    rw [partialDeriv_mul hfD hmD, hInner, partialDeriv_inv_at hhD hne, hx (hs hsx)]
  · have hza : x ∉ tsupport a := fun h => hsx (tsupport_mul_subset_left h)
    have hfz := image_eq_zero_of_notMem_tsupport hsx
    have hdf := partialDeriv_eq_zero_of_notMem_tsupport hsx i
    have hda := partialDeriv_eq_zero_of_notMem_tsupport hza i
    simp [da, hfz, hdf, hda]

/-- The reciprocal cutoff has the same compact support restriction as the
annular bump. The profiles only need to be smooth on the crossing patch. -/
theorem reciprocalCutoff_test {a h θ : R3 → ℝ} {Ω : Set R3} (hΩ : IsOpen Ω)
    (ha : ContDiffOn ℝ ∞ a Ω) (hh : ContDiffOn ℝ ∞ h Ω)
    (hpos : ∀ x ∈ Ω, 0 < a x + h x) (hθ : IsTest θ) (hs : tsupport θ ⊆ Ω) :
    IsTest (fun x => θ x * (a x / (a x + h x))) ∧
      tsupport (fun x => θ x * (a x / (a x + h x))) ⊆ Ω := by
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun x => ?_, hθ.compact.mul_right⟩,
    tsupport_mul_subset_left.trans hs⟩
  by_cases hx : x ∈ tsupport θ
  · have hμ := hΩ.mem_nhds (hs hx)
    have ha' := ha.contDiffAt hμ
    have hh' := hh.contDiffAt hμ
    exact hθ.smooth.contDiffAt.mul (ha'.div (ha'.add hh') (hpos x (hs hx)).ne')
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- Coordinate differentiation of the actual reciprocal cutoff. -/
theorem reciprocalCutoff_partialDeriv {a h θ : R3 → ℝ} {x : R3} (i : Fin 3)
    (ha : DifferentiableAt ℝ a x) (hh : DifferentiableAt ℝ h x)
    (hθ : DifferentiableAt ℝ θ x) (hne : a x + h x ≠ 0) :
    partialDeriv i (fun y => θ y * (a y / (a y + h y))) x =
      partialDeriv i θ x * (a x / (a x + h x)) +
        θ x * ((partialDeriv i a x * (a x + h x) -
          a x * (partialDeriv i a x + partialDeriv i h x)) / (a x + h x) ^ 2) := by
  have hadd : DifferentiableAt ℝ (fun y => a y + h y) x := ha.add hh
  have hinv : DifferentiableAt ℝ (fun y => (a y + h y)⁻¹) x := hadd.inv hne
  have hmul : DifferentiableAt ℝ (fun y => a y * (a y + h y)⁻¹) x := ha.mul hinv
  have hi : partialDeriv i (fun y => a y * (a y + h y)⁻¹) x =
      a x * partialDeriv i (fun y => (a y + h y)⁻¹) x +
        partialDeriv i a x * (a x + h x)⁻¹ := partialDeriv_mul ha hinv i
  have hd : partialDeriv i (fun y => a y + h y) x =
      partialDeriv i a x + partialDeriv i h x := partialDeriv_add ha hh i
  simp only [div_eq_mul_inv]
  rw [partialDeriv_mul hθ hmul, hi, partialDeriv_inv_at hadd hne, hd]
  field_simp [hne]
  ring

/-- Smooth cutoffs at successive annular radii and the accompanying quotient
gradient. The local zero-energy identity is the test by the reciprocal orbital. -/
structure CutoffFamily (v : R3 → ℝ) where
  θ : ℕ → R3 → ℝ
  χ : ℕ → R3 → ℝ
  b : ℕ → R3 → ℝ
  z : ℕ → R3 → ℝ
  logGradient : ℕ → Fin 3 → R3 → ℝ
  quotient : ℕ → Fin 3 → R3 → ℝ
  θtest : ∀ n, IsTest (θ n)
  χtest : ∀ n, IsTest (χ n)
  quotient_integrable : ∀ n, Integrable (fun x => ∑ i, quotient n i x ^ 2)
  zeroEnergy : ∀ n, directionalEnergy (quotient n) =
    kinetic (χ n) + 2 * ∫ x, v x * χ n x ^ 2
  L : ℝ
  L_nonneg : 0 ≤ L
  reciprocalDerivative : ∀ n, ∀ᵐ x : R3,
    (0 ≤ b n x ∧ b n x ≤ 1) ∧ (0 ≤ z n x ∧ z n x ≤ 1) ∧
    ∀ i, |logGradient n i x| ≤ L ∧
      (1 + z n x) * partialDeriv i (χ n) x =
        b n x * partialDeriv i (θ n) x +
          z n x * χ n x * logGradient n i x + z n x * quotient n i x
  c : ℝ
  Cθ : ℝ
  Cχ : ℝ
  c_pos : 0 < c
  θlinear : ∀ᶠ n : ℕ in atTop, kinetic (θ n) ≤ Cθ * (n : ℝ)
  χlinear : ∀ᶠ n : ℕ in atTop, mass (χ n) ≤ Cχ * (n : ℝ)
  cubic : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 3 ≤ kinetic (χ n)

/-- A fixed half-strength form bound contradicts the cubic crossing cost. -/
theorem CutoffFamily.not_inInfinitesimalClass {v : R3 → ℝ} (d : CutoffFamily v) :
    ¬ InInfinitesimalClass v := by
  intro hv
  obtain ⟨C, hC, hbd⟩ := realCutoffBound hv
  have hLin (n : ℕ) :
      kinetic (d.χ n) ≤ 24 * kinetic (d.θ n) + (72 * d.L ^ 2 + 3 * C) * mass (d.χ n) := by
    have hWeighted := (hbd (d.χ n) (d.χtest n)).2
    have hQ : directionalEnergy (d.quotient n) ≤
        2 * kinetic (d.χ n) + 2 * C * mass (d.χ n) := by
      rw [d.zeroEnergy]
      linarith
    have hθ := integral_kinetic (d.θ n) (d.θtest n)
    have hm := integral_mass (d.χ n) (d.χtest n)
    have hq := d.quotient_integrable n
    have hupper := integral_mono_ae (integral_kinetic (d.χ n) (d.χtest n))
      (((hθ.const_mul 6).add (hm.const_mul (18 * d.L ^ 2))).add (hq.const_mul (3 / 8)))
      ((d.reciprocalDerivative n).mono fun x hx => by
        rcases hx with ⟨⟨hb₀, hb₁⟩, ⟨hz₀, hz₁⟩, hpoint⟩
        have hg := Finset.sum_le_sum fun (i : Fin 3) (_ : i ∈ Finset.univ) =>
          derivative_sq_le hb₀ hb₁ hz₀ hz₁ d.L_nonneg (hpoint i).1 (hpoint i).2
        refine hg.trans_eq ?_
        simp only [Pi.add_apply, Fin.sum_univ_three]
        ring)
    let A (x : R3) := 6 * ∑ i, partialDeriv i (d.θ n) x ^ 2
    let B (x : R3) := 18 * d.L ^ 2 * d.χ n x ^ 2
    let P (x : R3) := (3 / 8 : ℝ) * ∑ i, d.quotient n i x ^ 2
    have hA : Integrable A := hθ.const_mul 6
    have hB : Integrable B := hm.const_mul _
    have hP : Integrable P := hq.const_mul _
    have hAB : Integrable (fun x => A x + B x) := hA.add hB
    have hi : (∫ x, A x + B x + P x) =
        (6 * kinetic (d.θ n) + 18 * d.L ^ 2 * mass (d.χ n)) +
          (3 / 8 : ℝ) * directionalEnergy (d.quotient n) := by
      rw [integral_add hAB hP, integral_add hA hB]
      dsimp only [A, B, P, kinetic, directionalEnergy, mass]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    change kinetic (d.χ n) ≤ ∫ x, A x + B x + P x at hupper
    rw [hi] at hupper
    nlinarith only [hupper, hQ]
  have hK : 0 ≤ 72 * d.L ^ 2 + 3 * C := by positivity
  let K := 24 * d.Cθ + (72 * d.L ^ 2 + 3 * C) * d.Cχ
  have hBound : ∀ᶠ n : ℕ in atTop, kinetic (d.χ n) ≤ K * (n : ℝ) :=
    (d.θlinear.and d.χlinear).mono fun n hn => by
      calc
        _ ≤ _ := hLin n
        _ ≤ 24 * (d.Cθ * (n : ℝ)) + (72 * d.L ^ 2 + 3 * C) * (d.Cχ * (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hn.1 (by norm_num))
            (mul_le_mul_of_nonneg_left hn.2 hK)
        _ = _ := by unfold K; ring
  obtain ⟨n, hcub, hbound, hn, hn1⟩ :=
    (d.cubic.and (hBound.and ((eventually_gt_atTop (⌈K / d.c⌉₊)).and
      (eventually_gt_atTop (0 : ℕ))))).exists
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hnreal : K / d.c < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
  have hmul : K < d.c * (n : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ d.c_pos).mp hnreal
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnle : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn1)
    nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hnle)]
  have hcon := hcub.trans hbound
  have hcancel : d.c * (n : ℝ) ^ 2 ≤ K := by
    apply (mul_le_mul_iff_right₀ hnpos).mp
    calc
      _ = d.c * (n : ℝ) ^ 3 := by ring
      _ ≤ _ := by simpa only [mul_comm K] using hcon
  exact (hmul.trans_le ((mul_le_mul_of_nonneg_left hsq d.c_pos.le).trans hcancel)).false

/-- Data supplied by the crossing comparison and the three annular estimates.
The profiles and zero orbital are fixed while the annulus expands. -/
structure SmoothCutoffFamily (v : R3 → ℝ) where
  patch : Set R3
  patch_open : IsOpen patch
  h : R3 → ℝ
  dh : Fin 3 → R3 → ℝ
  a : R3 → ℝ
  h_sol : IsOrbitalSolution v h dh 0
  v_integrable : LocallyIntegrable v volume
  h_smooth : ContDiffOn ℝ ∞ h patch
  a_smooth : ContDiffOn ℝ ∞ a patch
  h_pos : ∀ x ∈ patch, 0 < h x
  a_pos : ∀ x ∈ patch, 0 < a x
  h_gradient : ∀ i, ∀ᵐ x, x ∈ patch → dh i x = partialDeriv i h x
  logBound : ℝ
  logBound_nonneg : 0 ≤ logBound
  logBound_applies : ∀ i x, x ∈ patch → |partialDeriv i a x / a x| ≤ logBound
  θ : ℕ → R3 → ℝ
  θ_test : ∀ n, IsTest (θ n)
  θ_support : ∀ n, tsupport (θ n) ⊆ patch
  c : ℝ
  Cθ : ℝ
  Cχ : ℝ
  c_pos : 0 < c
  θ_linear : ∀ᶠ n : ℕ in atTop, kinetic (θ n) ≤ Cθ * (n : ℝ)
  χ_linear : ∀ᶠ n : ℕ in atTop,
    mass (fun x => θ n x * (a x / (a x + h x))) ≤ Cχ * (n : ℝ)
  χ_cubic : ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ 3 ≤ kinetic (fun x => θ n x * (a x / (a x + h x)))

/-- The smooth cutoff family supplies the exact reciprocal contradiction. -/
theorem SmoothCutoffFamily.not_inInfinitesimalClass {v : R3 → ℝ} (d : SmoothCutoffFamily v) :
    ¬ InInfinitesimalClass v := by
  classical
  let χ (n : ℕ) (x : R3) := d.θ n x * (d.a x / (d.a x + d.h x))
  let b (x : R3) := if x ∈ d.patch then d.a x / (d.a x + d.h x) else 0
  let z (x : R3) := if x ∈ d.patch then 1 - b x else 0
  let ℓ (i : Fin 3) (x : R3) := if x ∈ d.patch then partialDeriv i d.a x / d.a x else 0
  let q (n : ℕ) (i : Fin 3) (x : R3) :=
    d.h x * quotientGradient d.h d.dh (χ n) (fun j y => partialDeriv j (χ n) y) i x
  have hχ (n : ℕ) : IsTest (χ n) ∧ tsupport (χ n) ⊆ d.patch :=
    reciprocalCutoff_test d.patch_open d.a_smooth d.h_smooth
      (fun x hx => add_pos (d.a_pos x hx) (d.h_pos x hx)) (d.θ_test n) (d.θ_support n)
  have hZero (n : ℕ) : Integrable (fun x => ∑ i, q n i x ^ 2) ∧
      directionalEnergy (q n) = kinetic (χ n) + 2 * ∫ x, v x * χ n x ^ 2 :=
    localZeroEnergy_smooth d.v_integrable d.h_sol d.patch_open (hχ n).1 (hχ n).2
      d.h_smooth (fun x hx => (d.h_pos x hx).ne') d.h_gradient
  refine (CutoffFamily.not_inInfinitesimalClass
    ⟨d.θ, χ, fun _ => b, fun _ => z, fun _ => ℓ, q, d.θ_test, fun n => (hχ n).1,
      fun n => (hZero n).1, fun n => (hZero n).2, d.logBound, d.logBound_nonneg,
      ?_, d.c, d.Cθ, d.Cχ, d.c_pos, d.θ_linear, d.χ_linear, d.χ_cubic⟩)
  intro n
  filter_upwards [ae_all_iff.2 d.h_gradient] with x hder
  by_cases hx : x ∈ d.patch
  · have ha := d.a_pos x hx
    have hh := d.h_pos x hx
    have hA := (d.a_smooth.contDiffAt (d.patch_open.mem_nhds hx)).differentiableAt (by simp)
    have hH := (d.h_smooth.contDiffAt (d.patch_open.mem_nhds hx)).differentiableAt (by simp)
    have hΘ := (d.θ_test n).smooth.differentiable (by simp) x
    have hB : 0 ≤ b x ∧ b x ≤ 1 ∧ 0 ≤ z x ∧ z x ≤ 1 := by
      have hb := reciprocal_derivative (θ := 0) (da := 0) (dh := 0) (dθ := 0) ha hh
      simpa only [b, z, hx, ite_true] using
        And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 hb.2.2.2.1))
    rcases hB with ⟨hb₀, hb₁, hz₀, hz₁⟩
    refine ⟨⟨hb₀, hb₁⟩, ⟨hz₀, hz₁⟩, fun i => ⟨?_, ?_⟩⟩
    · simpa only [ℓ, hx, ite_true] using d.logBound_applies i x hx
    · have hp := reciprocalCutoff_partialDeriv i hA hH hΘ (add_pos ha hh).ne'
      have hquot : q n i x = partialDeriv i (χ n) x - χ n x * (partialDeriv i d.h x / d.h x) := by
        dsimp only [q, quotientGradient]
        rw [hder i hx]
        field_simp [hh.ne']
        ring
      simp only [b, z, ℓ, hx, ite_true, hquot, χ, hp]
      exact (reciprocal_derivative (θ := d.θ n x) (da := partialDeriv i d.a x)
        (dh := partialDeriv i d.h x) (dθ := partialDeriv i (d.θ n) x) ha hh).2.2.2.2
  · have hχz (i : Fin 3) : partialDeriv i (χ n) x = 0 :=
      partialDeriv_eq_zero_of_notMem_tsupport (fun h => hx ((hχ n).2 h)) i
    simp only [b, z, ℓ, hx, ite_false, abs_zero, hχz, zero_le_one, le_refl, true_and, zero_mul,
      mul_zero, add_zero, forall_const]
    exact ⟨d.logBound_nonneg, trivial⟩

end MolecularGround.Fractional.ReciprocalCrossing
