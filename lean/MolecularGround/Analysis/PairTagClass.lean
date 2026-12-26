module

public import MolecularGround.Analysis.PairPath
public import MolecularGround.Analysis.PairPrimitiveEquation

/-!
# The tag of a function on a slice

A slice is an affine map `w` from the configurations of one group of electrons into the pairs
`(X, U)`. The operator `normalizedHigherTag` of a function `φ ∘ w` is a combination of `φ` and its
first and second derivatives along the slice. The factors are smooth in the angles and polynomials
in the log.
-/

open Filter Topology Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

section Slice

variable {k q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of `normalizedHigherTag` in terms of the value `z`, the first derivatives `z₁` and the
second derivatives `z₂`. -/
def tagForm (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ) (j : ℤ) (l : ℝ)
    (X : Config k) (z : ℂ) (z₁ z₂ : Fin k × Fin 3 → ℂ) : ℂ :=
  let g := seriesLogAmplitude γ j l
  mol.tagMultipole (h - 1) X y • z - if h = 2 then (1 / 2 : ℝ) • ∑ e, (z₂ e +
    ((2 * partialDeriv e g X) • z₁ e +
      (partialDeriv e (partialDeriv e g) X + partialDeriv e g X ^ 2) • z)) else 0

lemma tagForm_smul (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ) (j : ℤ) (l : ℝ)
    (X : Config k) (c : ℝ) (z : ℂ) (z₁ z₂ : Fin k × Fin 3 → ℂ) :
    tagForm mol h y γ j l X (c • z) (fun e => c • z₁ e) (fun e => c • z₂ e) =
      c • tagForm mol h y γ j l X z z₁ z₂ := by
  simp only [tagForm, smul_sub, smul_comm _ c, ← smul_add, ← Finset.smul_sum]
  split_ifs <;> simp

lemma hasSum_tagForm (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ) (j : ℤ) (l : ℝ)
    (X : Config k) {z : ℕ → ℂ} {z₁ z₂ : ℕ → Fin k × Fin 3 → ℂ} {x : ℂ} {x₁ x₂ : Fin k × Fin 3 → ℂ}
    (h0 : HasSum z x) (h1 : ∀ e, HasSum (z₁ · e) (x₁ e)) (h2 : ∀ e, HasSum (z₂ · e) (x₂ e)) :
    HasSum (fun n => tagForm mol h y γ j l X (z n) (z₁ n) (z₂ n))
      (tagForm mol h y γ j l X x x₁ x₂) := by
  refine (h0.const_smul _).sub ?_
  by_cases hh : h = 2
  · simp only [hh, ite_true]
    exact (hasSum_sum fun e _ => (h2 e).add (((h1 e).const_smul _).add
      (h0.const_smul _))).const_smul _
  · simp only [hh, ite_false]
    exact hasSum_zero

lemma partialDeriv_comp_slice {w : Config k → E} {T : Config k →L[ℝ] E}
    (hw : ∀ Y, HasFDerivAt w T Y) {φ : E → ℂ} {Y : Config k} (hφ : DifferentiableAt ℝ φ (w Y))
    (e : Fin k × Fin 3) : partialDeriv e (fun Y => φ (w Y)) Y =
      fderiv ℝ φ (w Y) (T (EuclideanSpace.single e 1)) := by
  have h : HasFDerivAt (fun Y => φ (w Y)) _ Y := hφ.hasFDerivAt.comp (g := φ) Y (hw Y)
  rw [partialDeriv, h.fderiv]
  rfl

lemma normalizedHigherTag_slice {w : Config k → E} {T : Config k →L[ℝ] E}
    (hw : ∀ Y, HasFDerivAt w T Y) (hw' : ContDiff ℝ ∞ w) {φ : E → ℂ} {X : Config k}
    (hφ : ContDiffAt ℝ ∞ φ (w X)) (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ)
    (j : ℤ) (l : ℝ) :
    normalizedHigherTag mol h y γ j l (fun _ Y => φ (w Y)) X =
      tagForm mol h y γ j l X (φ (w X)) (fun e => fderiv ℝ φ (w X) (T (EuclideanSpace.single e 1)))
        fun e => fderiv ℝ (fun b => fderiv ℝ φ b (T (EuclideanSpace.single e 1))) (w X)
          (T (EuclideanSpace.single e 1)) := by
  have h1 : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ φ (w Y) :=
    hw'.continuous.continuousAt.eventually (((hφ.of_le (m := 1) (by simp)).eventually
      (by simp)).mono fun _ hb => hb.differentiableAt (by simp))
  have h2 (e : Fin k × Fin 3) : partialDeriv e (partialDeriv e fun Y => φ (w Y)) X =
      fderiv ℝ (fun b => fderiv ℝ φ b (T (EuclideanSpace.single e 1))) (w X)
        (T (EuclideanSpace.single e 1)) := by
    have h3 : partialDeriv e (fun Y => φ (w Y)) =ᶠ[𝓝 X] _ :=
      h1.mono fun Y hY => partialDeriv_comp_slice hw hY e
    rw [partialDeriv, h3.fderiv_eq]
    exact partialDeriv_comp_slice hw (φ := fun b => fderiv ℝ φ b (T (EuclideanSpace.single e 1)))
      (((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)) e
  have h4 : ContDiffAt ℝ ∞ (fun Y => φ (w Y)) X := hφ.comp X hw'.contDiffAt
  simp only [normalizedHigherTag, tagForm]
  rw [laplacian_eq_sum_partialDeriv_at h4, ← Finset.sum_add_distrib]
  simp only [h2, partialDeriv_comp_slice hw h1.self_of_nhds]

/-- The tag of a function that does not depend on the log depends only on the germ. -/
lemma normalizedHigherTag_congr {φ ψ : Config k → ℂ} {X : Config k} (hφ : φ =ᶠ[𝓝 X] ψ)
    (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ) (j : ℤ) (l : ℝ) :
    normalizedHigherTag mol h y γ j l (fun _ => φ) X =
      normalizedHigherTag mol h y γ j l (fun _ => ψ) X := by
  simp only [normalizedHigherTag, (InnerProductSpace.laplacian_congr_nhds hφ).eq_of_nhds,
    partialDeriv, hφ.fderiv_eq, hφ.eq_of_nhds]

/-- The log amplitude is affine in the log `l`. -/
lemma partialDeriv_seriesLogAmplitude_affine {C : Set (Config k)} (hC : IsOpenCone C)
    {γ : Config k → ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (j l : ℝ) {X : Config k} (hX : X ∈ C)
    (e : Fin k × Fin 3) :
    partialDeriv e (seriesLogAmplitude γ j l) X =
        partialDeriv e (seriesLogAmplitude γ j 0) X - l * partialDeriv e γ X ∧
      partialDeriv e (partialDeriv e (seriesLogAmplitude γ j l)) X =
        partialDeriv e (partialDeriv e (seriesLogAmplitude γ j 0)) X -
          l * partialDeriv e (partialDeriv e γ) X := by
  have h1 : ContDiffOn ℝ ∞ (seriesLogAmplitude γ j 0) C :=
    ((contDiffOn_const.mul hC.contDiffOn_log_norm).sub (hγ.mul hC.contDiffOn_log_norm)).sub
      (contDiffOn_const.mul hγ)
  have key {u v : Config k → ℝ} (hu : ContDiffOn ℝ ∞ u C) (hv : ContDiffOn ℝ ∞ v C)
      {Y : Config k} (hY : Y ∈ C) : partialDeriv e (fun Y => u Y - l * v Y) Y =
        partialDeriv e u Y - l * partialDeriv e v Y := by
    have hu' := (hu.contDiffAt (hC.isOpen.mem_nhds hY)).differentiableAt (by simp)
    have hv' := (hv.contDiffAt (hC.isOpen.mem_nhds hY)).differentiableAt (by simp)
    simp only [partialDeriv]
    rw [fderiv_fun_sub hu' (hv'.const_mul l), fderiv_const_mul hv']
    rfl
  have h2 : seriesLogAmplitude γ j l = fun Y => seriesLogAmplitude γ j 0 Y - l * γ Y := by
    funext Y
    simp [seriesLogAmplitude]
  rw [h2]
  refine ⟨key h1 hγ hX, ?_⟩
  rw [← key (contDiffOn_partialDeriv hC.isOpen h1 e) (contDiffOn_partialDeriv hC.isOpen hγ e) hX,
    partialDeriv, partialDeriv, Filter.EventuallyEq.fderiv_eq]
  filter_upwards [hC.isOpen.mem_nhds hX] with Y hY using key h1 hγ hY

/-- A factor `‖X‖ ^ i` in the function is a shift of the power `j`. -/
lemma normalizedHigherTag_zpow_shift {C C' : Set (Config k)} (hC : IsOpenCone C)
    (hC' : IsOpen C') (hCC : C' ⊆ C) {γ : Config k → ℝ} (hγ : ContDiffOn ℝ ∞ γ C) {X : Config k}
    (hX : X ∈ C') (hX' : ‖X‖ = 1) {φ : Config k → ℂ} (hφ : ContDiffOn ℝ ∞ φ C')
    {b : ℝ → Config k → ℂ} {l : ℝ} (i j : ℤ)
    (hb : ∀ Y ∈ C', (‖Y‖ ^ i : ℝ) • b (l + Real.log ‖Y‖) Y = φ Y) (mol : Molecule) (h : ℕ)
    (y : Fin q → R3) :
    normalizedHigherTag mol h y γ (j + i) l b X =
      normalizedHigherTag mol h y γ j l (fun _ => φ) X := by
  have hg (p : ℝ) : ContDiffOn ℝ ∞ (seriesLogAmplitude γ p l) C' :=
    (((contDiffOn_const.mul hC.contDiffOn_log_norm).sub (hγ.mul hC.contDiffOn_log_norm)).sub
      (contDiffOn_const.mul hγ)).mono hCC
  have h1 (Y : Config k) (hY : Y ∈ C') : 0 < ‖Y‖ := norm_pos_iff.2 (hC.ne_zero Y (hCC hY))
  have h2 (Y : Config k) (hY : Y ∈ C') : Real.exp (i * Real.log ‖Y‖) = ‖Y‖ ^ i := by
    rw [mul_comm, ← Real.rpow_def_of_pos (h1 Y hY), Real.rpow_intCast]
  let f : Config k → ℂ := fun Y => b (l + Real.log ‖Y‖) Y
  have h3 : ContDiffOn ℝ ∞ f C' := by
    refine ((contDiffOn_const (c := -(i : ℝ))).mul
      (hC.contDiffOn_log_norm.mono hCC)).exp.smul hφ |>.congr fun Y hY => ?_
    change _ = Real.exp (-(i : ℝ) * Real.log ‖Y‖) • φ Y
    rw [← hb Y hY, smul_smul, neg_mul, Real.exp_neg, h2 Y hY, inv_mul_cancel₀
      (zpow_ne_zero _ (h1 Y hY).ne'), one_smul]
  have h5 : b l X = φ X := by simpa [hX'] using hb X hX
  have h4 : f X = φ X := by simp only [f, hX', Real.log_one, add_zero, h5]
  have h6 : seriesLogAmplitude γ ((j + i : ℤ) : ℝ) l X = seriesLogAmplitude γ (j : ℝ) l X := by
    simp [seriesLogAmplitude, hX']
  have h7 : (fun Y => Real.exp (seriesLogAmplitude γ ((j + i : ℤ) : ℝ) l Y) • f Y) =ᶠ[𝓝 X]
      fun Y => Real.exp (seriesLogAmplitude γ (j : ℝ) l Y) • φ Y := by
    filter_upwards [hC'.mem_nhds hX] with Y hY
    rw [← hb Y hY, smul_smul, ← h2 Y hY, ← Real.exp_add]
    congr 2
    simp only [seriesLogAmplitude]
    push_cast
    ring
  have h8 := laplacian_exp_smul_normalized _ f hC' hX (hg ((j + i : ℤ) : ℝ)) h3
  have h9 := laplacian_exp_smul_normalized _ φ hC' hX (hg j) hφ
  rw [InnerProductSpace.laplacian_congr_nhds h7 |>.eq_of_nhds, h9, h6] at h8
  have h10 := smul_right_injective ℂ (Real.exp_ne_zero _) h8
  simp only [h4] at h10
  simp only [normalizedHigherTag, h5]
  rw [← h10]

end Slice

section Class

variable {m k q : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}
  {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {r : ℤ}

/-- At the pair `p.1` itself the coefficient is `u ^ κ • f`. -/
lemma pairPath_self (hV' : V ⊆ pairNonparallel m) {a : Config m × Config 1} (ha : a ∈ V)
    (t τ : ℝ) : pairPath D d f (t * (‖a.1‖ / ‖a.2‖))
      (pairCharacteristicOuterLog D d τ t - Real.log ‖a.1‖) a =
        Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) • f (a, t) τ := by
  have h1 := norm_ne_zero_iff.2 (hV' ha).1
  have h2 := norm_ne_zero_iff.2 (hV' ha).2.1
  have h3 : t * (‖a.1‖ / ‖a.2‖) * (‖a.2‖ / ‖a.1‖) = t := by field_simp
  simp only [pairPath, h3, pairCharacteristicOuterLog, sub_add_cancel]

/-- The tag along a slice through the pair itself is the multipole times the function plus a
function of the same class that does not depend on the electrons that stay. -/
theorem IsPairAdmissiblePolynomial.exists_sliceTag
    (hf : IsPairAdmissiblePolynomial V (d / D) f r) {C : Set (Config k)} (hC : IsOpenCone C)
    (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (Q : Config m × Config 1 →L[ℝ] Config k) (T : Config k →L[ℝ] Config m × Config 1)
    (hVC : ∀ a ∈ V, Q a ∈ C) {w : Config m × Config 1 → Config k → Config m × Config 1}
    (hw : ∀ a Y, HasFDerivAt (w a) T Y) (hw' : ∀ a, ContDiff ℝ ∞ (w a)) (hwa : ∀ a, w a (Q a) = a)
    {γ : Config k → ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (mol : Molecule) (h : ℕ) (j : ℤ)
    {l : (Config m × Config 1) × ℝ → ℝ → ℝ} (hl : IsPairAdmissiblePolynomial V (d / D) l 0) :
    ∃ S, IsPairAdmissiblePolynomial V (d / D) S r ∧ ∀ {q : ℕ} (y : Fin q → R3), ∀ a ∈ V,
      ∀ t ∈ Ioo 0 (d / D), ∀ τ,
        Real.exp (-(pairPhaseResidue D d a * Real.log (1 - D * t / d))) •
          normalizedHigherTag mol h y γ j (l (a, t) τ) (fun _ Y => pairPath D d f
            (t * (‖a.1‖ / ‖a.2‖)) (pairCharacteristicOuterLog D d τ t - Real.log ‖a.1‖) (w a Y))
              (Q a) = mol.tagMultipole (h - 1) (Q a) y • f (a, t) τ + S (a, t) τ := by
  have hT : 0 < d / D := div_pos hd hD
  let v (e : Fin k × Fin 3) : Config m × Config 1 := T (EuclideanSpace.single e 1)
  have hsm {φ : Config k → ℝ} (hφ : ContDiffOn ℝ ∞ φ C) :
      IsPairAdmissiblePolynomial V (d / D) (fun p _ => φ (Q p.1)) 0 :=
    .of_ratio (.of_contDiffOn hV hT (hφ.comp Q.contDiff.contDiffOn hVC))
  have haff {φ ψ : Config k → ℝ} (hφ : ContDiffOn ℝ ∞ φ C) (hψ : ContDiffOn ℝ ∞ ψ C) :
      IsPairAdmissiblePolynomial V (d / D) (fun p τ => φ (Q p.1) - l p τ * ψ (Q p.1)) 0 :=
    ((hsm hφ).add ((add_zero (0 : ℤ)) ▸ hl.smul (hsm hψ.neg))).congr fun a _ t _ τ => by
      simp [sub_eq_add_neg]
  have h0 : ContDiffOn ℝ ∞ (seriesLogAmplitude γ j 0) C :=
    ((contDiffOn_const.mul hC.contDiffOn_log_norm).sub (hγ.mul hC.contDiffOn_log_norm)).sub
      (contDiffOn_const.mul hγ)
  have h1 (e : Fin k × Fin 3) : IsPairAdmissiblePolynomial V (d / D) (fun p τ =>
      partialDeriv e (seriesLogAmplitude γ j (l p τ)) (Q p.1)) 0 :=
    (haff (contDiffOn_partialDeriv hC.isOpen h0 e) (contDiffOn_partialDeriv hC.isOpen hγ e)).congr
      fun a ha t _ τ => (partialDeriv_seriesLogAmplitude_affine hC hγ j _ (hVC a ha) e).1
  have h2 (e : Fin k × Fin 3) : IsPairAdmissiblePolynomial V (d / D) (fun p τ =>
      partialDeriv e (partialDeriv e (seriesLogAmplitude γ j (l p τ))) (Q p.1)) 0 :=
    (haff (contDiffOn_partialDeriv hC.isOpen (contDiffOn_partialDeriv hC.isOpen h0 e) e)
      (contDiffOn_partialDeriv hC.isOpen (contDiffOn_partialDeriv hC.isOpen hγ e) e)).congr
      fun a ha t _ τ => (partialDeriv_seriesLogAmplitude_affine hC hγ j _ (hVC a ha) e).2
  have h3 (e : Fin k × Fin 3) := hf.directional hV hV' hD hd (v e)
  let c : ℝ := if h = 2 then -(1 / 2) else 0
  have h4 (e : Fin k × Fin 3) := (((h3 e).directional hV hV' hD hd (v e)).add
    (((zero_add r) ▸ ((h1 e).add (h1 e)).smul (h3 e)).add ((zero_add r) ▸
      ((h2 e).add ((add_zero (0 : ℤ)) ▸ (h1 e).smul (h1 e))).smul hf)))
  refine ⟨_, (zero_add r) ▸ (of_ratio (.of_analyticAt hT fun _ _ _ _ =>
    analyticAt_const (v := c))).smul (.sum h4), fun y a ha t ht τ => ?_⟩
  have h5 : t * (‖a.1‖ / ‖a.2‖) * (‖a.2‖ / ‖a.1‖) ∈ Ioo 0 (d / D) := by
    have h6 := norm_ne_zero_iff.2 (hV' ha).1
    have h7 := norm_ne_zero_iff.2 (hV' ha).2.1
    rwa [show t * (‖a.1‖ / ‖a.2‖) * (‖a.2‖ / ‖a.1‖) = t by field_simp]
  have h6 := fun l' => hf.fderiv_pairPath hV hV' hD hd (l := l') ha h5
  rw [normalizedHigherTag_slice (hw a) (hw' a) ((hwa a).symm ▸ (h6 _).1), hwa]
  simp only [(h6 _).2, hf.fderiv_fderiv_pairPath hV hV' hD hd ha h5, pairPath_self hV' ha]
  rw [tagForm_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  simp only [tagForm, c, sub_eq_add_neg, ← two_mul, ← pow_two, smul_eq_mul]
  split_ifs <;> simp [v]

end Class

end MolecularGround
