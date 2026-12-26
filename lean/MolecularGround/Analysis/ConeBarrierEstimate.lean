module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Analysis.ConeBarrier
public import MolecularGround.Analysis.EscapePatch
public import MolecularGround.Analysis.PolynomialWeight
public import MolecularGround.Proofs.SlowVariation

/-!
# An estimate with a polynomial loss on a cone

Let `w` be in `H²`, with every exponential rate below `D` in the positions `X` of the electrons that
leave and an exponential weight in the other electrons, for the directions near `ν`, and let
`(H_n - E) w` have the same weights. If moreover `e^{D|X|} |X|^{-A} (H_n - E) w` is square
integrable and `A` is large, then so is `e^{D|X|} |X|^{-A-1} w` for the directions closer to `ν`
(`exists_cone_estimate`). The proof takes the weighted inequality for `φ w` with a cutoff `φ` to
these directions and the weights `(D - ε)|X| - δ coneBarrier κ ν X - A log |X|`, and `ε → 0`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {m : ℕ}

/-- The derivatives of a homogeneous function of degree one. -/
lemma exists_bound_of_homogeneous {f : Config m → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ X, f (t • X) = t * f X) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ X, X ≠ 0 → ∀ j ∈ Finset.Icc 1 4, ‖iteratedFDeriv ℝ j f X‖ ≤ C * ‖X‖ ^ (1 - j : ℤ) := by
  have h1 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (j ≠ 0 → ∀ X, X ≠ 0 →
      ‖iteratedFDeriv ℝ j f X‖ ≤ C * ‖X‖ ^ (1 - j : ℝ)) := by
    intro j
    by_cases hj : j = 0
    · exact ⟨0, le_rfl, fun h => absurd hj h⟩
    obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le hf (d := 1) (c := fun _ => 0)
      (fun t ht X _ => by rw [hom t ht, Real.rpow_one, add_zero]) hj
    exact ⟨C, hC, fun _ => h⟩
  choose C hC h using h1
  refine ⟨∑ j ∈ Finset.Icc 1 4, C j, Finset.sum_nonneg fun j _ => hC j, fun X hX j hj => ?_⟩
  have h2 := h j (by have := (Finset.mem_Icc.1 hj).1; omega) X hX
  rw [show (1 - j : ℝ) = ((1 - j : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) hj)
    (zpow_nonneg (norm_nonneg _) _))

/-- The exponent with the barrier. -/
def barrierExponent (κ : ℝ) (ν : Config m) (ε δ : ℝ) (X : Config m) : ℝ :=
  -(ε * ‖X‖ + δ * coneBarrier κ ν X)

lemma contDiffOn_barrierExponent (κ : ℝ) (ν : Config m) (ε δ : ℝ) :
    ContDiffOn ℝ ∞ (barrierExponent κ ν ε δ) {0}ᶜ :=
  ((contDiffOn_const.mul fun _ hX => (contDiffAt_norm ℝ hX).contDiffWithinAt).add
    (contDiffOn_const.mul (contDiffOn_coneBarrier κ ν))).neg

lemma barrierExponent_smul (κ : ℝ) (ν : Config m) (ε δ : ℝ) {t : ℝ} (ht : 0 < t) (X : Config m) :
    barrierExponent κ ν ε δ (t • X) = t * barrierExponent κ ν ε δ X := by
  rw [barrierExponent, barrierExponent, coneBarrier_smul κ ν ht, norm_smul,
    Real.norm_of_nonneg ht.le]
  ring

/-- For small coefficients the derivatives of the exponent are small. -/
lemma exists_barrierExponent_bound (κ : ℝ) (ν : Config m) {δ₀ : ℝ} (h0 : 0 < δ₀) :
    ∃ δ₁ > 0, ∀ ε ∈ Set.Icc 0 δ₁, ∀ δ ∈ Set.Icc 0 δ₁, ∀ X : Config m, X ≠ 0 →
      ∀ j ∈ Finset.Icc 1 4, ‖iteratedFDeriv ℝ j (barrierExponent κ ν ε δ) X‖ ≤
        δ₀ * ‖X‖ ^ (1 - j : ℤ) := by
  have hn : ContDiffOn ℝ ∞ (fun X : Config m => ‖X‖) {0}ᶜ := fun _ hX =>
    (contDiffAt_norm ℝ hX).contDiffWithinAt
  obtain ⟨C₁, hC₁, h1⟩ := exists_bound_of_homogeneous hn
    fun t ht X => by rw [norm_smul, Real.norm_of_nonneg ht.le]
  obtain ⟨C₂, hC₂, h2⟩ := exists_bound_of_homogeneous (contDiffOn_coneBarrier κ ν)
    fun t ht X => coneBarrier_smul κ ν ht X
  refine ⟨δ₀ / (C₁ + C₂ + 1), by positivity, fun ε hε δ hδ X hX j hj => ?_⟩
  have ho : IsOpen ({0}ᶜ : Set (Config m)) := isOpen_compl_singleton
  have c1 : ContDiffAt ℝ j (fun X : Config m => ‖X‖) X :=
    ((hn X hX).contDiffAt (ho.mem_nhds hX)).of_le (by exact_mod_cast le_top)
  have c2 : ContDiffAt ℝ j (coneBarrier κ ν) X :=
    ((contDiffOn_coneBarrier κ ν X hX).contDiffAt (ho.mem_nhds hX)).of_le
      (by exact_mod_cast le_top)
  have h3 : iteratedFDeriv ℝ j (barrierExponent κ ν ε δ) X =
      -(ε • iteratedFDeriv ℝ j (fun X : Config m => ‖X‖) X +
        δ • iteratedFDeriv ℝ j (coneBarrier κ ν) X) := by
    have h4 : barrierExponent κ ν ε δ =
        -((fun Y : Config m => ε • ‖Y‖) + fun Y => δ • coneBarrier κ ν Y) := by
      funext Y
      simp [barrierExponent]
    rw [h4, iteratedFDeriv_neg_apply, iteratedFDeriv_add_apply (c1.const_smul ε)
      (c2.const_smul δ), iteratedFDeriv_const_smul_apply' c1, iteratedFDeriv_const_smul_apply' c2]
  have hz : 0 ≤ ‖X‖ ^ (1 - j : ℤ) := zpow_nonneg (norm_nonneg _) _
  rw [h3, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.1, Real.norm_of_nonneg hδ.1]
  have h5 := mul_le_mul hε.2 (h1 X hX j hj) (norm_nonneg _) (by positivity)
  have h6 := mul_le_mul hδ.2 (h2 X hX j hj) (norm_nonneg _) (by positivity)
  refine (add_le_add h5 h6).trans ?_
  have h7 : δ₀ / (C₁ + C₂ + 1) * (C₁ * ‖X‖ ^ (1 - j : ℤ)) +
      δ₀ / (C₁ + C₂ + 1) * (C₂ * ‖X‖ ^ (1 - j : ℤ)) =
        δ₀ * ((C₁ + C₂) / (C₁ + C₂ + 1)) * ‖X‖ ^ (1 - j : ℤ) := by ring
  rw [h7]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0.le ?_) hz
  rw [div_le_one (by positivity)]
  linarith

variable {n q : ℕ}

/-- A function that lives in `Ω`, with a weight that is bounded by another one there. -/
lemma eLpNorm_smul_le_of_support {Ω : Set (Config n)} (hΩ : MeasurableSet Ω) {a a' : Config n → ℝ}
    {z z' : Config n → ℂ} (hm : AEStronglyMeasurable (fun x => a x • z x) volume)
    (h0 : ∀ x ∉ Ω, z x = 0) (h : ∀ x ∈ Ω, ‖a x • z x‖ ≤ ‖a' x • z' x‖) :
    eLpNorm (fun x => a x • z x) 2 volume ≤
      eLpNorm (fun x => a' x • z' x) 2 (volume.restrict Ω) := by
  have h1 : (fun x => a x • z x) = Ω.indicator fun x => a x • z x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h0 x hx, smul_zero]
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  refine eLpNorm_mono_ae hm.restrict ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx using h x hx

/-- **An estimate with a polynomial loss on a cone.** -/
theorem exists_cone_estimate (hWI : WeightedIdentity) (mol : Molecule) (e : Division n m q)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) : ∃ A₀ > 0, ∀ A ≥ A₀, ∃ R₀ ≥ 1, ∀ (E : ℝ)
    {ν : Config m} {κ b R : ℝ}, ‖ν‖ = 1 → 0 < κ → κ ≤ 1 / 2 → 0 < b → 8 * κ ≤ (c / 2) ^ 2 →
    (∀ X : Config m, (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → (∀ j, c * ‖X‖ ≤ ‖pos X j‖) ∧
      ∀ j k, j ≠ k → c * ‖X‖ ≤ ‖pos X j - pos X k‖) → R₀ ≤ R →
    ∃ ε₀ > 0, ∃ C : ℝ≥0, ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian w g l →
      (∀ ε > 0, MemLp (fun x => Real.exp ((D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖) • w x) 2
        (volume.restrict (coneRegion e ν κ (2 * R)))) →
      (∀ ε > 0, MemLp (fun x => Real.exp ((D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖) •
        mol.shifted E w l x) 2 (volume.restrict (coneRegion e ν κ (2 * R)))) →
      eLpNorm (fun x => (‖e.leaving x‖⁻¹ *
          Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖)) • w x) 2
          (volume.restrict (coneInterior e ν (κ / 4) (2 * R))) ≤
        C * (eLpNorm (fun x => Real.exp ((D - ε₀) * ‖e.leaving x‖ + b * ‖e.staying x‖) • w x) 2
            (volume.restrict (coneRegion e ν κ (2 * R))) +
          eLpNorm (fun x => Real.exp ((D - ε₀) * ‖e.leaving x‖ + b * ‖e.staying x‖) •
            mol.shifted E w l x) 2 (volume.restrict (coneRegion e ν κ (2 * R)))) +
        eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖) •
            mol.shifted E w l x) 2 (volume.restrict (coneRegion e ν κ (2 * R))) := by
  obtain ⟨A₀, hA₀, h1⟩ := exists_polynomial_pointwise mol e hc (a := c / 2) (by linarith) hD
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  obtain ⟨R₀, hR₀, h2⟩ := h1 A hA
  refine ⟨R₀, hR₀, fun E ν κ b R hν hκ hκ' hb hκc hsep hR => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have h2R : 0 < 2 * R := by linarith
  set Ω := coneRegion e ν κ (2 * R) with hΩ
  have mΩ : MeasurableSet Ω := (isClosed_coneRegion e ν κ (2 * R)).measurableSet
  obtain ⟨ψ, φ, C₀, hC₀, hφ, -⟩ := exists_isCutoff e ν hκ h2R
  set δ₀ : ℝ := min 1 (D / 4) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  obtain ⟨δ₁, hδ₁, hbound⟩ := exists_barrierExponent_bound κ ν hδ₀0
  set δ : ℝ := min δ₁ (min D (b * (κ / 8))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδD : δ ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b * (κ / 8) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, hC₁⟩ := hφ.exists_source_le mΩ mol E e (sub_nonneg.2 hδD) hb.le
  refine ⟨δ, hδ0, (Real.exp (D * (2 * (2 * R)))).toNNReal * C₁, fun w l g h hw hs => ?_⟩
  have geo : ∀ x ∈ Ω, R ≤ ‖e.leaving x‖ ∧ ‖e.staying x‖ ≤ c / 2 * ‖e.leaving x‖ ∧
      (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := by
    intro x hx
    obtain ⟨h3, h4, h5⟩ := coneRegion_geometry hν hκ hκ' hx
    refine ⟨by linarith, le_of_sq_le_sq (h5.trans ?_) (by positivity), h3⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hκc (sq_nonneg _)
  obtain ⟨lv, hv, hS⟩ := h.cutoff hφ
  specialize hS mol E
  set v : Config n → ℂ := fun x => φ x • w x with hvdef
  set dv : Fin n × Fin 3 → Config n → ℂ := fun i x => φ x • g i x + partialDeriv i φ x • w x
  have hvΩ : ∀ x ∉ Ω, v x = 0 := fun x hx => by
    change φ x • w x = 0
    rw [hφ.eq_zero x hx, zero_smul]
  have mr := e.continuous_leaving.norm
  have mshift := (h.memLp_shifted (mol := mol) (E := E)).aestronglyMeasurable
  set P := eLpNorm (fun x => Real.exp ((D - δ) * ‖e.leaving x‖ + b * ‖e.staying x‖) • w x) 2
    (volume.restrict Ω) with hP
  set Q := eLpNorm (fun x => Real.exp ((D - δ) * ‖e.leaving x‖ + b * ‖e.staying x‖) •
    mol.shifted E w l x) 2 (volume.restrict Ω) with hQ
  set S := eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖) •
    mol.shifted E w l x) 2 (volume.restrict Ω) with hSdef
  have mcut : AEStronglyMeasurable (cutoffSource φ w g) volume := by
    have h3 : cutoffSource φ w g = fun x => mol.shifted E v lv x - φ x • mol.shifted E w l x := by
      funext x
      rw [hS, add_sub_cancel_left]
    rw [h3]
    exact (hv.memLp_shifted (mol := mol) (E := E)).aestronglyMeasurable.sub
      (hφ.smooth.continuous.aestronglyMeasurable.smul mshift)
  -- The estimate for one weight.
  have key : ∀ ε ∈ Set.Ioc 0 δ₁, eLpNorm (fun x => (‖e.leaving x‖⁻¹ *
      Real.exp (radialWeight D (-A) (barrierExponent κ ν ε δ) (e.leaving x))) • v x) 2 volume ≤
        ((Real.exp (D * (2 * (2 * R)))).toNNReal * C₁ : ℝ≥0) * (P + Q) + S := by
    intro ε hε
    set f := barrierExponent κ ν ε δ with hf
    have hfs : ContDiffOn ℝ ∞ f {0}ᶜ := contDiffOn_barrierExponent κ ν ε δ
    obtain ⟨G, hG, hfG⟩ := exists_radialWeight_extension hfs D (-A) hR0
    set F : Config n → ℝ := fun x => G (e.leaving x) with hF
    have hFs : ContDiff ℝ ∞ F := contDiff_leaving hG
    set s := farRegion e c (c / 2) δ₀ R f with hsdef
    have hsc : IsClosed s := isClosed_farRegion e c _ δ₀ hR0 hfs
    have hΩs : ∀ x ∈ Ω, x ∈ s := by
      intro x hx
      obtain ⟨h3, h4, h5⟩ := geo x hx
      have h6 := hsep _ h5
      exact ⟨h3, h4, h6.1, h6.2, hbound ε ⟨hε.1.le, hε.2⟩ δ ⟨hδ0.le, hδ1⟩ _
        (norm_pos_iff.1 (by linarith))⟩
    have hvs : ∀ x ∉ s, v x = 0 := fun x hx => hvΩ x fun h => hx (hΩs x h)
    obtain ⟨M, hM⟩ : ∃ M, IsTameOn s F M :=
      isTameOn_farWeight (min_le_left _ _) hR1 hfs hG hfG
    have hFx : ∀ x ∈ Ω, F x = radialWeight D (-A) f (e.leaving x) := fun x hx =>
      (hfG _ (geo x hx).1).self_of_nhds
    have hlog : ∀ x ∈ Ω, 0 ≤ A * Real.log ‖e.leaving x‖ := fun x hx =>
      mul_nonneg (hA₀.le.trans hA) (Real.log_nonneg (hR1.trans (geo x hx).1))
    have hFε : ∀ x ∈ Ω, F x ≤ (D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖ := by
      intro x hx
      have h3 := hlog x hx
      have h4 := mul_nonneg hδ0.le (coneBarrier_nonneg κ ν (e.leaving x))
      have h5 : 0 ≤ b * ‖e.staying x‖ := by positivity
      rw [hFx x hx, radialWeight, hf, barrierExponent]
      linarith
    have hFS : ∀ x ∈ Ω, F x ≤ D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖ := by
      intro x hx
      have h4 := mul_nonneg hδ0.le (coneBarrier_nonneg κ ν (e.leaving x))
      have h5 : 0 ≤ ε * ‖e.leaving x‖ := mul_nonneg hε.1.le (norm_nonneg _)
      rw [hFx x hx, radialWeight, hf, barrierExponent]
      linarith
    have mF : Continuous fun x => Real.exp (F x) := Real.continuous_exp.comp hFs.continuous
    have hu : MemLp (fun x => Real.exp (F x) • v x) 2 volume := by
      refine memLp_smul_of_le mΩ (hw ε hε.1) mF.measurable
        hv.hasH1Gradient.memLp.aestronglyMeasurable hvΩ (fun x => ?_) zero_le_one fun x hx => ?_
      · rw [hvdef, norm_smul, Real.norm_of_nonneg (hφ.nonneg x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x)
      · rw [abs_of_pos (Real.exp_pos _), one_mul]
        exact Real.exp_le_exp.2 (hFε x hx)
    -- The two parts of the source.
    have hφs : ∀ x ∉ Ω, φ x • mol.shifted E w l x = 0 := fun x hx => by
      rw [hφ.eq_zero x hx, zero_smul]
    have hφn : ∀ x, ‖φ x • mol.shifted E w l x‖ ≤ ‖mol.shifted E w l x‖ := fun x => by
      rw [norm_smul, Real.norm_of_nonneg (hφ.nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x)
    have mφ : AEStronglyMeasurable (fun x => φ x • mol.shifted E w l x) volume :=
      hφ.smooth.continuous.aestronglyMeasurable.smul mshift
    have hp1 : eLpNorm (fun x => Real.exp (F x) • φ x • mol.shifted E w l x) 2 volume ≤ S := by
      refine eLpNorm_smul_le_of_support mΩ (mF.aestronglyMeasurable.smul mφ) hφs fun x hx => ?_
      rw [norm_smul (Real.exp (F x)), norm_smul (Real.exp _), Real.norm_of_nonneg
        (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.2 (hFS x hx)) (hφn x) (norm_nonneg _) (Real.exp_pos _).le
    have hp1' : MemLp (fun x => Real.exp (F x) • φ x • mol.shifted E w l x) 2 volume := by
      refine memLp_smul_of_le mΩ (hs ε hε.1) mF.measurable mφ hφs hφn zero_le_one fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _), one_mul]
      exact Real.exp_le_exp.2 (hFε x hx)
    have hp2 : eLpNorm (fun x => Real.exp (F x) • cutoffSource φ w g x) 2 volume ≤
        ((Real.exp (D * (2 * (2 * R)))).toNNReal * C₁ : ℝ≥0) * (P + Q) := by
      rw [ENNReal.coe_mul, mul_assoc]
      refine le_trans ?_ (mul_le_mul_right (hC₁ w l g h) _)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (mF.aestronglyMeasurable.smul mcut)
        (ae_of_all _ fun x => ?_) 2
      change ‖Real.exp (F x) • cutoffSource φ w g x‖ ≤ _
      by_cases hx : x ∉ Ω ∨ x ∈ coneInterior e ν κ (2 * R)
      · rw [cutoffSource_eq_zero hφ hx, smul_zero, norm_zero]
        positivity
      push Not at hx
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have h3 := barrier_exponent_le (e := e) hκ hκ' hD.le hδ0.le hδD le_rfl hb.le hδb hx.2
      have h4 := hlog x hx.1
      have h5 : 0 ≤ ε * ‖e.leaving x‖ := mul_nonneg hε.1.le (norm_nonneg _)
      rw [abs_of_pos h2R] at h3
      rw [hFx x hx.1, radialWeight, hf, barrierExponent]
      linarith
    have hsum : (fun x => Real.exp (F x) • mol.shifted E v lv x) =
        (fun x => Real.exp (F x) • φ x • mol.shifted E w l x) +
          fun x => Real.exp (F x) • cutoffSource φ w g x := by
      funext x
      rw [Pi.add_apply, ← smul_add, ← hS]
    have hsrc : eLpNorm (fun x => Real.exp (F x) • mol.shifted E v lv x) 2 volume ≤
        ((Real.exp (D * (2 * (2 * R)))).toNNReal * C₁ : ℝ≥0) * (P + Q) + S := by
      rw [hsum]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [add_comm]
      exact add_le_add hp2 hp1
    have hp : MemLp (fun x => Real.exp (F x) • mol.shifted E v lv x) 2 volume := by
      rw [hsum]
      refine hp1'.add (lt_of_le_of_lt hp2 (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
      exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hw δ hδ0).eLpNorm_ne_top,
        lt_top_iff_ne_top.2 (hs δ hδ0).eLpNorm_ne_top⟩
    obtain ⟨h3, h4⟩ := weighted_inequality_source hWI hv hsc hvs hM hu hp
    refine le_trans ?_ hsrc
    have h5 : (fun x => (‖e.leaving x‖⁻¹ * Real.exp (radialWeight D (-A) f (e.leaving x))) • v x) =
        fun x => (‖e.leaving x‖⁻¹ * Real.exp (F x)) • v x := by
      funext x
      by_cases hx : x ∈ Ω
      · rw [hFx x hx]
      · rw [hvΩ x hx, smul_zero, smul_zero]
    have h6 : MemLp (fun x => (‖e.leaving x‖⁻¹ * Real.exp (F x)) • v x) 2 volume := by
      refine hu.mono ((mr.measurable.inv.mul mF.measurable).aestronglyMeasurable.smul
        hv.hasH1Gradient.memLp.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Ω
      · change _ ≤ ‖Real.exp (F x) • v x‖
        rw [norm_smul _ (v x), norm_smul _ (v x), norm_mul, norm_inv, norm_norm]
        refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ?_)
          (norm_nonneg _)
        exact inv_le_one_of_one_le₀ (hR1.trans (geo x hx).1)
      · simp [hvΩ x hx]
    rw [h5]
    refine ennreal_le_of_sq_le ?_
    rw [eLpNorm_sq_eq_ofReal h6, eLpNorm_sq_eq_ofReal hp]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h4)
    have hz := ae_weightedGradient_eq_zero F hv.hasH1Gradient hsc hvs
    refine le_trans (integral_mono_ae (h6.integrable_norm_pow two_ne_zero)
      (hM.integrable_weightedDensity (mol := mol) hvs h3 hz) ?_)
        (le_add_of_nonneg_left (integral_nonneg fun x => by positivity))
    filter_upwards [hz, h2 δ₀ (min_le_left _ _) (min_le_right _ _) R hR f G hfs
      (fun t ht X => barrierExponent_smul κ ν ε δ ht X) hG hfG v dv] with x h7 h8
    by_cases hx : x ∈ s
    · refine le_trans (le_of_eq ?_) (h8 hx)
      rw [mul_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
    · change ‖(‖e.leaving x‖⁻¹ * Real.exp (F x)) • v x‖ ^ 2 ≤ _
      simp [weightedDensity, hessianForm, h7 hx, hvs x hx]
  -- The limit of the weights.
  set ε : ℕ → ℝ := fun k => δ₁ / (k + 1) with hε
  have hε0 : ∀ k, ε k ∈ Set.Ioc 0 δ₁ := fun k =>
    ⟨by positivity, div_le_self hδ₁.le (by linarith [k.cast_nonneg (α := ℝ)])⟩
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa [hε, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ₁
  have mrad : ∀ t : ℝ, Measurable fun x => ‖e.leaving x‖⁻¹ *
      Real.exp (radialWeight D (-A) (barrierExponent κ ν t δ) (e.leaving x)) := by
    intro t
    have h3 : Measurable (coneBarrier κ ν) := by
      have h4 : Continuous Real.smoothTransition := Real.smoothTransition.continuous
      have h5 : Measurable fun X : Config m => ⟪ν, X⟫_ℝ := (innerSL ℝ ν).continuous.measurable
      exact measurable_norm.mul (h4.measurable.comp
        (((measurable_const.sub (h5.mul measurable_norm.inv)).mul_const _).sub_const _))
    have h4 : Measurable (radialWeight D (-A) (barrierExponent κ ν t δ)) :=
      ((measurable_norm.const_mul D).add
        ((measurable_norm.const_mul t).add (h3.const_mul δ)).neg).add
          ((Real.measurable_log.comp measurable_norm).const_mul (-A))
    exact mr.measurable.inv.mul (Real.measurable_exp.comp
      (h4.comp e.continuous_leaving.measurable))
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := volume)
    (f := fun k x => (‖e.leaving x‖⁻¹ * Real.exp (radialWeight D (-A)
      (barrierExponent κ ν (ε k) δ) (e.leaving x))) • v x)
    (fun k => (mrad (ε k)).aestronglyMeasurable.smul
      hv.hasH1Gradient.memLp.aestronglyMeasurable)
    (fun x => (‖e.leaving x‖⁻¹ * Real.exp (radialWeight D (-A)
      (barrierExponent κ ν 0 δ) (e.leaving x))) • v x)
    ((mrad 0).aestronglyMeasurable.smul hv.hasH1Gradient.memLp.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      have h3 : Continuous fun t => (‖e.leaving x‖⁻¹ * Real.exp (radialWeight D (-A)
          (barrierExponent κ ν t δ) (e.leaving x))) • v x := by
        unfold radialWeight barrierExponent
        fun_prop
      exact (h3.tendsto 0).comp hεt)
  have hlim' := hlim.trans ((liminf_le_liminf
    (Eventually.of_forall fun k => key (ε k) (hε0 k))).trans (liminf_const _).le)
  refine le_trans ?_ hlim'
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem (isOpen_coneInterior e ν (κ / 4) (2 * R)).measurableSet]
    with x hx
  have hx1 : (1 - κ / 8) * ‖x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := by
    have := hx.2.le
    rwa [show κ / 4 / 2 = κ / 8 by ring] at this
  have h3 : coneBarrier κ ν (e.leaving x) = 0 := coneBarrier_eq_zero hκ
    ((mul_le_mul_of_nonneg_left (norm_leaving_le e x) (by linarith)).trans hx1)
  have h4 : φ x = 1 := hφ.eq_one x ⟨hx.1, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)) hx.2⟩
  simp only [hvdef, h4, one_smul, radialWeight, barrierExponent, h3]
  congr 3
  ring

end MolecularGround
