module

public import MolecularGround.Analysis.StretchedSolution

/-!
# The operator of the equation on the curve

The equation of an eigenvector at the points `x_p + z a(x_p) + ζ b(x_p)`, with the weight
`e^{r √(1 + |x|²)}`, has the matrix `bentMatrix`. The matrix is bounded, with a bound that does not
depend on `b` (`exists_coefficient_bound`), and holomorphic in `z` and `ζ`
(`differentiableOn_bentMatrix`). Its form is bounded below by the gradient
(`IsBend.isCoerciveOn`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {C L Y T ρ r₁ D r : ℝ} {a b : ℝ → ℝ}

/-- The matrix of the equation at the points of the curve. -/
def bentMatrix (mol : Molecule) (E r : ℝ) (a b : ℝ → ℝ) (w : ℂ × ℂ) (x : Config n) :
    Option (Option (Fin n × Fin 3)) → Option (Option (Fin n × Fin 3)) → ℂ :=
  formMatrix (fun p => (bentSpeed a b w (x p) ^ 2)⁻¹)
    (fun p => bentSecond a b w (x p) / bentSpeed a b w (x p))
    (fun p => partialDeriv p (fun x => r * roundLength x) x)
    (mol.complexEnergy (fun p => bentPoint a b w (x p)) / mol.nearness x) E

/-- The rotation that makes the form positive. -/
def curveTurn (κ : ℝ) : ℂ := star (1 + κ * Complex.I)

lemma IsBend.norm_le (h : IsBend C L Y T ρ r₁ a b) {w : ℂ × ℂ} (hw : w ∈ bendDomain T ρ r₁) :
    ‖w.1‖ ≤ T + 1 ∧ ‖w.2‖ * L ≤ 1 := by
  obtain ⟨s, hs0, hsT, hs⟩ := exists_of_mem_stadium h.T_nonneg hw.1
  have h1 : ‖w.2‖ < r₁ := by simpa using hw.2
  have hL : 0 ≤ L := (abs_nonneg _).trans (h.abs_deriv_le 0)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hs.le
  have h2 := h.small
  have h3 : 1 ≤ (1 + C * T) ^ 2 := by
    have := mul_nonneg h.C_nonneg h.T_nonneg
    nlinarith
  refine ⟨?_, ?_⟩
  · have h4 : ‖s • -Complex.I‖ = s := by
      rw [norm_smul, norm_neg, Complex.norm_I, mul_one, Real.norm_of_nonneg hs0]
    have h5 := norm_add_le (w.1 - s • -Complex.I) (s • -Complex.I)
    rw [sub_add_cancel, h4] at h5
    linarith [h.ρ_le]
  · have h4 : 0 ≤ ρ * C + r₁ * L :=
      add_nonneg (mul_nonneg hρ h.C_nonneg) (mul_nonneg ((norm_nonneg _).trans h1.le) hL)
    have h5 : ‖w.2‖ * L ≤ r₁ * L := mul_le_mul_of_nonneg_right h1.le hL
    nlinarith [mul_nonneg hρ h.C_nonneg]

/-- One bound for all coefficients. It does not depend on `b`. -/
lemma exists_coefficient_bound (mol : Molecule) (n : ℕ) (E C Y T D : ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (L ρ r₁ r : ℝ) (a b : ℝ → ℝ), IsBend C L Y T ρ r₁ a b → (∀ b k, |mol.position b k| ≤ Y) →
    0 ≤ r → r ≤ D → ∀ w ∈ bendDomain T ρ r₁, ‖curveTurn (C * T)‖ ≤ M ∧ ‖(E : ℂ)‖ ≤ M ∧
      ∀ x : Config n, (∀ p, ‖(bentSpeed a b w (x p) ^ 2)⁻¹‖ ≤ M) ∧
      (∀ p, ‖bentSecond a b w (x p) / bentSpeed a b w (x p)‖ ≤ M) ∧
      (∀ p, |partialDeriv p (fun x => r * roundLength x) x| ≤ M) ∧
      ‖mol.complexEnergy (fun p => bentPoint a b w (x p)) / mol.nearness x‖ ≤ M := by
  set κ : ℝ := C * T with hκ
  set A : ℝ := (T + 1) * |C / Y| + 1 with hA
  set Q : ℝ := (1 + ∑ b, mol.charge b) * (2 * (1 + κ)) with hQ
  refine ⟨1 + |κ| + |E| + |D| + 2 * (1 + |κ|) + |A| * (2 * (1 + |κ|)) + |Q|, ?_, ?_⟩
  · have := abs_nonneg κ
    have := abs_nonneg E
    have := abs_nonneg D
    have := abs_nonneg Q
    have : 0 ≤ |A| * (2 * (1 + |κ|)) := by positivity
    linarith
  intro L ρ r₁ r a b h hY hr hrD w hw
  have hκ0 : 0 ≤ κ := mul_nonneg h.C_nonneg h.T_nonneg
  rw [abs_of_nonneg hκ0]
  have e1 := abs_nonneg E
  have e2 := abs_nonneg D
  have e3 := abs_nonneg Q
  have e4 : 0 ≤ |A| * (2 * (1 + κ)) := by positivity
  refine ⟨?_, ?_, fun x => ⟨fun p => ?_, fun p => ?_, fun p => ?_, ?_⟩⟩
  · rw [curveTurn, norm_star]
    refine (norm_one_add_mul_I_le hκ0).trans ?_
    linarith
  · rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have h1 := (h.isTame_speed hw (x p)).norm_inv_sq_le hκ0
    rw [← inv_pow, norm_pow]
    linarith
  · have h1 := (h.isTame_speed hw (x p)).norm_inv_sq_le hκ0
    have h2 : ‖(bentSpeed a b w (x p))⁻¹‖ ≤ 2 * (1 + κ) := by
      refine abs_le_of_sq_le_sq' (?_ : _ ^ 2 ≤ _) (by positivity) |>.2
      nlinarith
    have h3 : ‖bentSecond a b w (x p)‖ ≤ |A| := by
      refine le_trans ?_ (le_abs_self A)
      obtain ⟨h4, h5⟩ := h.norm_le hw
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul h4 ((h.second_left _).trans (le_abs_self _)) (abs_nonneg _)
          (by linarith [h.T_nonneg])
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (h.second_right _) (norm_nonneg _)).trans h5
    rw [div_eq_mul_inv, norm_mul]
    refine (mul_le_mul h3 h2 (norm_nonneg _) (abs_nonneg _)).trans ?_
    linarith
  · have h1 : partialDeriv p (fun x => r * roundLength x) x = r * partialDeriv p roundLength x :=
      partialDeriv_const_mul contDiff_roundLength r p x
    rw [h1, abs_mul, abs_of_nonneg hr]
    have h2 := mul_le_of_le_one_right hr (abs_partialDeriv_roundLength_le p x)
    linarith [le_abs_self D]
  · have h1 := (h.complexEnergy mol hY x).2 w hw
    have h2 := mol.nearness_nonneg x
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2]
    refine (div_le_of_le_mul₀ h2 (abs_nonneg Q) (h1.trans ?_)).trans (by linarith)
    exact mul_le_mul_of_nonneg_right (le_abs_self Q) h2

section Measurable

variable {X : Type*} [MeasurableSpace X]

lemma measurable_complexInverseDistance {f g : X → Fin 3 → ℂ} (hf : ∀ k, Measurable fun x => f x k)
    (hg : ∀ k, Measurable fun x => g x k) :
    Measurable fun x => complexInverseDistance (f x) (g x) := by
  unfold complexInverseDistance
  exact (Finset.measurable_fun_sum _ fun k _ => ((hf k).sub (hg k)).pow_const 2).pow_const _

lemma measurable_complexEnergy (mol : Molecule) {f : X → Fin n × Fin 3 → ℂ}
    (hf : ∀ p, Measurable fun x => f x p) : Measurable fun x => mol.complexEnergy (f x) := by
  unfold Molecule.complexEnergy
  refine Measurable.add (Measurable.neg ?_) ?_
  · refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun b _ => ?_
    exact Measurable.const_mul (measurable_complexInverseDistance (f := fun x k => f x (j, k))
      (g := fun _ k => (mol.position b k : ℂ)) (fun k => hf (j, k)) fun k => measurable_const) _
  · refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => ?_
    split_ifs
    · exact measurable_complexInverseDistance (f := fun x i => f x (j, i))
        (g := fun x i => f x (k, i)) (fun i => hf (j, i)) fun i => hf (k, i)
    · exact measurable_const

lemma measurable_formMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {k j : X → ι → ℂ}
    {f : X → ι → ℝ} {w : X → ℂ} {E : ℂ} (hk : ∀ p, Measurable fun x => k x p)
    (hj : ∀ p, Measurable fun x => j x p) (hf : ∀ p, Measurable fun x => ((f x p : ℝ) : ℂ))
    (hw : Measurable w) : Measurable fun x => formMatrix (k x) (j x) (f x) (w x) E := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' => ?_
  rcases i with _ | _ | p
  · exact measurable_const
  · rcases i' with _ | _ | p'
    · exact hw
    · exact ((Finset.measurable_fun_sum _ fun p _ =>
        ((hk p).mul (hf p)).mul ((hf p).sub (hj p))).const_mul _).neg.sub measurable_const
    · exact ((hk p').mul ((hf p').sub (hj p'))).const_mul _
  · rcases i' with _ | _ | p'
    · exact measurable_const
    · exact (((hk p).mul (hf p)).const_mul _).neg
    · simp only [formMatrix]
      split_ifs
      · exact (hk p).const_mul _
      · exact measurable_const

end Measurable

lemma measurable_bentMatrix (mol : Molecule) (E r : ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (w : ℂ × ℂ) : Measurable (bentMatrix mol E r a b w : Config n → _) := by
  have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2
  have hx : ∀ p, Measurable fun x : Config n => x p := fun p =>
    (EuclideanSpace.proj p : Config n →L[ℝ] ℝ).continuous.measurable
  have hr : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ p,
      Measurable fun x : Config n => ((f (x p) : ℝ) : ℂ) := fun hf p =>
    Complex.measurable_ofReal.comp (hf.continuous.measurable.comp (hx p))
  have hs : ∀ p, Measurable fun x : Config n => bentSpeed a b w (x p) := fun p =>
    (measurable_const.add ((hr (h1 ha) p).const_mul _)).add ((hr (h1 hb) p).const_mul _)
  have hs' : ∀ p, Measurable fun x : Config n => bentSecond a b w (x p) := fun p =>
    ((hr (h1 (h1 ha)) p).const_mul _).add ((hr (h1 (h1 hb)) p).const_mul _)
  have hp : ∀ p, Measurable fun x : Config n => bentPoint a b w (x p) := fun p =>
    ((Complex.measurable_ofReal.comp (hx p)).add ((hr ha p).const_mul _)).add
      ((hr hb p).const_mul _)
  have hE := measurable_complexEnergy mol hp
  have hW := hE.div (Complex.measurable_ofReal.comp (measurable_nearness mol))
  have hF : ∀ p, Measurable fun x : Config n =>
      ((partialDeriv p (fun x => r * roundLength x) x : ℝ) : ℂ) := fun p =>
    Complex.measurable_ofReal.comp
      (contDiff_partialDeriv (contDiff_mul_roundLength r) p).continuous.measurable
  have hk : ∀ p, Measurable fun x : Config n => (bentSpeed a b w (x p) ^ 2)⁻¹ := fun p =>
    ((hs p).pow_const 2).inv
  exact measurable_formMatrix hk (fun p => (hs' p).div (hs p)) hF hW

lemma differentiableOn_bentMatrix (h : IsBend C L Y T ρ r₁ a b) (mol : Molecule) (E r : ℝ)
    (hY : ∀ b k, |mol.position b k| ≤ Y) (x : Config n) :
    DifferentiableOn ℂ (fun w => bentMatrix mol E r a b w x) (bendDomain T ρ r₁) := by
  have h1 : ∀ s, DifferentiableOn ℂ (fun w => (bentSpeed a b w s ^ 2)⁻¹) (bendDomain T ρ r₁) := by
    intro s w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    have := (h.isTame_speed hw s).ne_zero
    unfold bentSpeed at this ⊢
    fun_prop (disch := positivity)
  have h2 : ∀ s, DifferentiableOn ℂ (fun w => bentSecond a b w s / bentSpeed a b w s)
      (bendDomain T ρ r₁) := by
    intro s w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    have := (h.isTame_speed hw s).ne_zero
    unfold bentSpeed at this ⊢
    unfold bentSecond
    fun_prop (disch := assumption)
  have h3 := (h.complexEnergy mol hY x).1.mul_const (mol.nearness x : ℂ)⁻¹
  simp only [← div_eq_mul_inv] at h3
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun i' => ?_
  rcases i with _ | _ | p
  · exact differentiableOn_const _
  · rcases i' with _ | _ | p'
    · exact h3
    · refine DifferentiableOn.sub_const (DifferentiableOn.neg (DifferentiableOn.const_mul
        (DifferentiableOn.fun_sum fun p _ => ?_) _)) _
      exact ((h1 _).mul_const _).mul ((differentiableOn_const _).sub (h2 _))
    · exact ((h1 _).mul ((differentiableOn_const _).sub (h2 _))).const_mul _
  · rcases i' with _ | _ | p'
    · exact differentiableOn_const _
    · exact (((h1 _).mul_const _).const_mul _).neg
    · simp only [bentMatrix, formMatrix]
      split_ifs
      · exact (h1 _).const_mul _
      · exact differentiableOn_const _

end MolecularGround
