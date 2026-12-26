module

public import MolecularGround.Analysis.Fields

/-!
# The Coulomb energy and derivatives along a common shift

For a pole of the Coulomb energy let `a` and `b` be the positions of the two particles. The field
`L_c` shifts both by the values of `ξ`, also a nucleus where `ξ` is zero. The derivative of
`1 / |a - b|` along the field is `1 / |a - b|` times `-(ξ(a) - ξ(b)) (a - b)_c / |a - b|²`, a
bounded function. Such functions form a class that is closed under these derivatives
(`IsPairFunction`). So a pole times a function with many derivatives along the fields has as many
derivatives in `L²` (`IsFieldRegular.pole_mul`).

The poles are regularized: `|a - b|` is replaced by `√(|a - b|² + ε²)`, and `ε` tends to zero.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- `√(|a - b|² + ε²)`. -/
def softDist (ε : ℝ) (a b : R3) : ℝ := √(‖a - b‖ ^ 2 + ε ^ 2)

/-- The bounded functions of two positions that arise from derivatives of a pole. -/
inductive IsPairFunction : (ℝ → R3 → R3 → ℝ) → Prop
  | const (t : ℝ) : IsPairFunction fun _ _ _ => t
  | dir (e : Fin 3) : IsPairFunction fun ε a b => (a e - b e) * (softDist ε a b)⁻¹
  | quot {ψ : R3 → ℝ} (hψ : IsTest ψ) : IsPairFunction fun ε a b => (ψ a - ψ b) * (softDist ε a b)⁻¹
  | add {s s' : ℝ → R3 → R3 → ℝ} : IsPairFunction s → IsPairFunction s' →
      IsPairFunction fun ε a b => s ε a b + s' ε a b
  | mul {s s' : ℝ → R3 → R3 → ℝ} : IsPairFunction s → IsPairFunction s' →
      IsPairFunction fun ε a b => s ε a b * s' ε a b

section Distance

variable {ε : ℝ} {a b : R3}

lemma softDist_nonneg : 0 ≤ softDist ε a b := Real.sqrt_nonneg _

lemma softDist_pos (hε : 0 < ε) : 0 < softDist ε a b := Real.sqrt_pos.2 (by positivity)

lemma norm_sub_le_softDist : ‖a - b‖ ≤ softDist ε a b :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma le_softDist : ε ≤ softDist ε a b :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma softDist_zero : softDist 0 a b = ‖a - b‖ := by simp [softDist, Real.sqrt_sq]

lemma norm_sub_mul_softDist_inv_le : ‖a - b‖ * (softDist ε a b)⁻¹ ≤ 1 :=
  mul_inv_le_one_of_le₀ norm_sub_le_softDist softDist_nonneg

lemma tendsto_softDist_inv (hab : a ≠ b) :
    Tendsto (fun ε => (softDist ε a b)⁻¹) (𝓝 0) (𝓝 (softDist 0 a b)⁻¹) := by
  refine Tendsto.inv₀ ?_ (by rw [softDist_zero]; exact norm_ne_zero_iff.2 (sub_ne_zero.2 hab))
  have h : Continuous fun ε => softDist ε a b := by
    unfold softDist
    fun_prop
  exact h.tendsto 0

/-- The derivative of the inverse distance along the field. -/
lemma hasDerivAt_softDist_inv (hε : 0 < ε) (α β : ℝ) (c : Fin 3) :
    HasDerivAt (fun t : ℝ => (softDist ε (a + (t * α) • EuclideanSpace.single c 1)
      (b + (t * β) • EuclideanSpace.single c 1))⁻¹)
      (-((α - β) * (softDist ε a b)⁻¹ * ((a c - b c) * (softDist ε a b)⁻¹) * (softDist ε a b)⁻¹))
      0 := by
  have h0 := softDist_pos (a := a) (b := b) hε
  have h1 : ∀ t : ℝ, ‖a + (t * α) • EuclideanSpace.single c (1 : ℝ) -
      (b + (t * β) • EuclideanSpace.single c 1)‖ ^ 2 =
        ‖a - b‖ ^ 2 + 2 * t * ((α - β) * (a c - b c)) + t ^ 2 * (α - β) ^ 2 := fun t => by
    have e1 : a + (t * α) • EuclideanSpace.single c (1 : ℝ) -
        (b + (t * β) • EuclideanSpace.single c 1) =
          a - b + (t * (α - β)) • EuclideanSpace.single c (1 : ℝ) := by module
    rw [e1, norm_add_sq_real, real_inner_smul_right, norm_smul, EuclideanSpace.inner_single_right]
    simp [mul_pow]
    ring
  have h2 : HasDerivAt (fun t : ℝ => ‖a - b‖ ^ 2 + 2 * t * ((α - β) * (a c - b c)) +
      t ^ 2 * (α - β) ^ 2 + ε ^ 2) (2 * ((α - β) * (a c - b c))) 0 := by
    have h3 := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ((α - β) * (a c - b c))).const_add
      (‖a - b‖ ^ 2)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ((α - β) ^ 2))
    refine (h3.add_const (ε ^ 2)).congr_deriv ?_
    simp
  have h4 : ‖a - b‖ ^ 2 + 2 * 0 * ((α - β) * (a c - b c)) + 0 ^ 2 * (α - β) ^ 2 + ε ^ 2 ≠ 0 := by
    have : 0 < ‖a - b‖ ^ 2 + ε ^ 2 := by positivity
    simpa using this.ne'
  have h5 := (h2.sqrt h4).inv (by
    refine (Real.sqrt_pos.2 ?_).ne'
    have : 0 < ‖a - b‖ ^ 2 + ε ^ 2 := by positivity
    simpa using this)
  have h6 : (fun t : ℝ => (softDist ε (a + (t * α) • EuclideanSpace.single c 1)
      (b + (t * β) • EuclideanSpace.single c 1))⁻¹) = fun t => (√(‖a - b‖ ^ 2 +
        2 * t * ((α - β) * (a c - b c)) + t ^ 2 * (α - β) ^ 2 + ε ^ 2))⁻¹ := funext fun t => by
    rw [softDist, h1]
  rw [h6]
  refine h5.congr_deriv ?_
  have h7 : √(‖a - b‖ ^ 2 + 2 * 0 * ((α - β) * (a c - b c)) + 0 ^ 2 * (α - β) ^ 2 + ε ^ 2) =
      softDist ε a b := by simp [softDist]
  rw [h7]
  field_simp

end Distance

namespace IsPairFunction

variable {s : ℝ → R3 → R3 → ℝ}

lemma bounded (hs : IsPairFunction s) : ∃ C, ∀ ε a b, |s ε a b| ≤ C := by
  induction hs with
  | const t => exact ⟨|t|, fun _ _ _ => le_rfl⟩
  | dir e =>
    refine ⟨1, fun ε a b => ?_⟩
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 softDist_nonneg)]
    exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (a - b) e)
      (inv_nonneg.2 softDist_nonneg)).trans norm_sub_mul_softDist_inv_le
  | quot hψ =>
    obtain ⟨K, hK⟩ := hψ.smooth.lipschitzWith_of_hasCompactSupport hψ.compact (by simp)
    refine ⟨K, fun ε a b => ?_⟩
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 softDist_nonneg)]
    refine (mul_le_mul_of_nonneg_right (hK.norm_sub_le a b)
      (inv_nonneg.2 softDist_nonneg)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right K.2 norm_sub_mul_softDist_inv_le
  | add _ _ h h' =>
    obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC'⟩ := h'
    exact ⟨C + C', fun ε a b => (abs_add_le _ _).trans (add_le_add (hC ε a b) (hC' ε a b))⟩
  | mul _ _ h h' =>
    obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC'⟩ := h'
    refine ⟨C * C', fun ε a b => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC ε a b) (hC' ε a b) (abs_nonneg _) ((abs_nonneg _).trans (hC ε a b))

lemma tendsto (hs : IsPairFunction s) {a b : R3} (hab : a ≠ b) :
    Tendsto (fun ε => s ε a b) (𝓝 0) (𝓝 (s 0 a b)) := by
  induction hs with
  | const t => exact tendsto_const_nhds
  | dir e => exact (tendsto_softDist_inv hab).const_mul _
  | quot hψ => exact (tendsto_softDist_inv hab).const_mul _
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'

/-- The class is closed under derivatives along the field. -/
lemma exists_deriv {ξ : R3 → ℝ} (hξ : IsTest ξ) (c : Fin 3) (hs : IsPairFunction s) :
    ∃ s', IsPairFunction s' ∧ ∀ ε, 0 < ε → ∀ a b, HasDerivAt
      (fun t : ℝ => s ε (a + (t * ξ a) • EuclideanSpace.single c 1)
        (b + (t * ξ b) • EuclideanSpace.single c 1)) (s' ε a b) 0 := by
  have hq := (quot hξ).mul (dir c)
  have hψ' : ∀ {ψ : R3 → ℝ}, IsTest ψ → ∀ a, HasDerivAt
      (fun t : ℝ => ψ (a + (t * ξ a) • EuclideanSpace.single c 1))
        (ξ a * partialDeriv c ψ a) 0 := fun {ψ} hψ a => by
    have h1 : HasDerivAt (fun t : ℝ => a + (t * ξ a) • EuclideanSpace.single c (1 : ℝ))
        ((1 * ξ a) • EuclideanSpace.single c (1 : ℝ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (ξ a)).smul_const _).const_add a
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ a)
        (a + ((0 : ℝ) * ξ a) • EuclideanSpace.single c (1 : ℝ)) := by
      simpa using (hψ.smooth.differentiable (by simp) a).hasFDerivAt
    refine (h2.comp_hasDerivAt 0 h1).congr_deriv ?_
    rw [one_mul, map_smul, smul_eq_mul, partialDeriv]
  induction hs with
  | const t => exact ⟨_, const 0, fun ε _ a b => hasDerivAt_const _ _⟩
  | dir e =>
    refine ⟨_, (((quot hξ).mul (const (if c = e then 1 else 0))).add
      ((const (-1)).mul ((dir e).mul hq))), fun ε hε a b => ?_⟩
    have h1 : ∀ (a : R3) (α : ℝ), HasDerivAt
        (fun t : ℝ => (a + (t * α) • EuclideanSpace.single c (1 : ℝ)) e)
          (α * if c = e then 1 else 0) 0 := fun a α => by
      have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const α).mul_const
        (if c = e then (1 : ℝ) else 0)).const_add (a e)
      refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [PiLp.single_apply, eq_comm]
    have h2 := ((h1 a (ξ a)).sub (h1 b (ξ b))).mul
      (hasDerivAt_softDist_inv (a := a) (b := b) hε (ξ a) (ξ b) c)
    refine h2.congr_deriv ?_
    simp only [Pi.sub_apply, zero_mul, zero_smul, add_zero]
    ring
  | @quot ψ hψ =>
    refine ⟨_, (quot ((hψ.partialDeriv c).smul hξ.smooth)).add
      ((const (-1)).mul ((quot hψ).mul hq)), fun ε hε a b => ?_⟩
    have h2 := ((hψ' hψ a).sub (hψ' hψ b)).mul
      (hasDerivAt_softDist_inv (a := a) (b := b) hε (ξ a) (ξ b) c)
    refine h2.congr_deriv ?_
    simp only [Pi.sub_apply, zero_mul, zero_smul, add_zero, smul_eq_mul]
    ring
  | add _ _ h h' =>
    obtain ⟨s₁, h1, h2⟩ := h
    obtain ⟨s₂, h3, h4⟩ := h'
    exact ⟨_, h1.add h3, fun ε hε a b => (h2 ε hε a b).add (h4 ε hε a b)⟩
  | @mul s₀ s₀' hs hs' h h' =>
    obtain ⟨s₁, h1, h2⟩ := h
    obtain ⟨s₂, h3, h4⟩ := h'
    refine ⟨_, (h1.mul hs').add (hs.mul h3), fun ε hε a b => ?_⟩
    refine ((h2 ε hε a b).mul (h4 ε hε a b)).congr_deriv ?_
    simp

lemma contDiff (hs : IsPairFunction s) {ε : ℝ} (hε : 0 < ε) {n : ℕ} {z z' : Config n → R3}
    (hz : ContDiff ℝ ∞ z) (hz' : ContDiff ℝ ∞ z') : ContDiff ℝ ∞ fun x => s ε (z x) (z' x) := by
  have h0 : ContDiff ℝ ∞ fun x => (softDist ε (z x) (z' x))⁻¹ := by
    have h1 : ∀ x, ‖z x - z' x‖ ^ 2 + ε ^ 2 ≠ 0 := fun x => by positivity
    exact ((((hz.sub hz').norm_sq ℝ).add contDiff_const).sqrt h1).inv fun x =>
      (softDist_pos hε).ne'
  induction hs with
  | const t => exact contDiff_const
  | dir e =>
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) e : R3 →L[ℝ] ℝ).contDiff (n := ∞)
    exact ((h2.comp hz).sub (h2.comp hz')).mul h0
  | quot hψ => exact ((hψ.smooth.comp hz).sub (hψ.smooth.comp hz')).mul h0
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'

end IsPairFunction

/-! ## The two particles of a pole -/

variable {n : ℕ} {mol : Molecule} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ξ : R3 → ℝ} {f h : Config n → F}

namespace Pole

/-- The position of the first particle. -/
def first : Pole mol n → Config n → R3
  | .inl p => fun x => pos x p.1
  | .inr p => fun x => pos x p.1.1

/-- The position of the second particle, a nucleus or an electron. -/
def second : Pole mol n → Config n → R3
  | .inl p => fun _ => mol.position p.2
  | .inr p => fun x => pos x p.1.2

lemma first_sub_second (p : Pole mol n) (x : Config n) :
    p.first x - p.second x = p.map x - p.center := by
  rcases p with p | p
  · rfl
  · simp [first, second, map, center]

lemma contDiff_first (p : Pole mol n) : ContDiff ℝ ∞ p.first := by
  rcases p with p | p <;> exact (posL _).contDiff

lemma contDiff_second (p : Pole mol n) : ContDiff ℝ ∞ p.second := by
  rcases p with p | p
  · exact contDiff_const
  · exact (posL _).contDiff

/-- The vector field `L_c`. -/
def _root_.MolecularGround.fieldVector (ξ : R3 → ℝ) (c : Fin 3) (x : Config n) : Config n :=
  WithLp.toLp 2 fun q => if q.2 = c then ξ (pos x q.1) else 0

lemma pos_add_fieldVector (c : Fin 3) (x : Config n) (t : ℝ) (j : Fin n) :
    pos (x + t • fieldVector ξ c x) j =
      pos x j + (t * ξ (pos x j)) • EuclideanSpace.single c 1 := by
  ext a
  simp [pos, fieldVector, PiLp.single_apply]

lemma alongField_eq (c : Fin 3) (a : Config n → ℝ) (x : Config n) :
    alongField ξ c a x = fderiv ℝ a x (fieldVector ξ c x) := by
  rw [fderiv_apply_eq_sum, Fintype.sum_prod_type, alongField]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [fieldVector]

/-- The function of the two particles, divided by their distance. -/
def quotient (p : Pole mol n) (s : ℝ → R3 → R3 → ℝ) (ε : ℝ) (x : Config n) : ℝ :=
  s ε (p.first x) (p.second x) * (softDist ε (p.first x) (p.second x))⁻¹

lemma quotient_const_zero (p : Pole mol n) (x : Config n) :
    p.quotient (fun _ _ _ => 1) 0 x = ‖p.map x - p.center‖⁻¹ := by
  rw [quotient, one_mul, softDist_zero, first_sub_second]

lemma ae_first_ne_second (p : Pole mol n) : ∀ᵐ x, p.first x ≠ p.second x := by
  filter_upwards [p.isRelative.ae_ne p.center] with x hx h1
  exact hx (by rw [← first_sub_second, h1, sub_self])

lemma abs_quotient_le (p : Pole mol n) {s : ℝ → R3 → R3 → ℝ} {C : ℝ} (hC : ∀ ε a b, |s ε a b| ≤ C)
    {x : Config n} (hx : p.first x ≠ p.second x) (ε : ℝ) :
    |p.quotient s ε x| ≤ C * ‖p.map x - p.center‖⁻¹ := by
  have h1 : 0 < ‖p.first x - p.second x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [quotient, abs_mul, abs_of_nonneg (inv_nonneg.2 softDist_nonneg), ← first_sub_second]
  exact mul_le_mul (hC _ _ _) (inv_anti₀ h1 norm_sub_le_softDist) (inv_nonneg.2 softDist_nonneg)
    ((abs_nonneg _).trans (hC 0 0 0))

/-- The derivative of a quotient along the field is a quotient. -/
lemma exists_alongField_quotient (hξ : IsTest ξ) (h0 : ∀ a, ξ (mol.position a) = 0) (c : Fin 3)
    {s : ℝ → R3 → R3 → ℝ} (hs : IsPairFunction s) : ∃ s', IsPairFunction s' ∧
      ∀ (p : Pole mol n) ε, 0 < ε → ∀ x, alongField ξ c (p.quotient s ε) x = p.quotient s' ε x := by
  obtain ⟨s₁, h1, h2⟩ := hs.exists_deriv hξ c
  refine ⟨_, h1.add ((IsPairFunction.const (-1)).mul (hs.mul ((IsPairFunction.quot hξ).mul
    (IsPairFunction.dir c)))), fun p ε hε x => ?_⟩
  have h3 : ∀ t : ℝ, p.first (x + t • fieldVector ξ c x) =
      p.first x + (t * ξ (p.first x)) • EuclideanSpace.single c 1 := fun t => by
    rcases p with p | p <;> exact pos_add_fieldVector _ _ _ _
  have h4 : ∀ t : ℝ, p.second (x + t • fieldVector ξ c x) =
      p.second x + (t * ξ (p.second x)) • EuclideanSpace.single c 1 := fun t => by
    rcases p with p | p
    · simp [second, h0]
    · exact pos_add_fieldVector _ _ _ _
  have h5 : ContDiff ℝ ∞ (p.quotient s ε) := by
    have h6 : ∀ x, ‖p.first x - p.second x‖ ^ 2 + ε ^ 2 ≠ 0 := fun x => by positivity
    exact (hs.contDiff hε p.contDiff_first p.contDiff_second).mul
      ((((p.contDiff_first.sub p.contDiff_second).norm_sq ℝ).add contDiff_const).sqrt h6 |>.inv
        fun x => (softDist_pos hε).ne')
  have h6 : HasDerivAt (fun t : ℝ => x + t • fieldVector ξ c x) (fieldVector ξ c x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fieldVector ξ c x)).const_add x
  have h7 : HasFDerivAt (p.quotient s ε) (fderiv ℝ (p.quotient s ε) x)
      (x + (0 : ℝ) • fieldVector ξ c x) := by
    simpa using (h5.differentiable (by simp) x).hasFDerivAt
  have h8 := h7.comp_hasDerivAt 0 h6
  have h9 := (h2 ε hε (p.first x) (p.second x)).mul
    (hasDerivAt_softDist_inv (a := p.first x) (b := p.second x) hε (ξ (p.first x))
      (ξ (p.second x)) c)
  rw [alongField_eq]
  refine h8.unique (h9.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun t => ?_))
  · simp only [zero_mul, zero_smul, add_zero, quotient]
    ring
  · simp only [Function.comp_apply, quotient, h3, h4, Pi.mul_apply]

variable [CompleteSpace F]

lemma memLp_quotient (p : Pole mol n) {s : ℝ → R3 → R3 → ℝ} (hs : IsPairFunction s)
    (hf : IsSobolev 1 f) : MemLp (fun x => p.quotient s 0 x • f x) 2 volume := by
  obtain ⟨g, hg, -⟩ := hf
  obtain ⟨C, hC⟩ := hs.bounded
  have h1 := (hg.hardy p.isRelative p.center).1
  have h2 : AEStronglyMeasurable (p.quotient s 0) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k : ℕ =>
      p.quotient s (1 / ((k : ℝ) + 1))) (fun k => ?_) ?_
    · have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
      exact ((hs.contDiff hε p.contDiff_first p.contDiff_second).continuous.mul
        (Continuous.inv₀ (((p.contDiff_first.continuous.sub p.contDiff_second.continuous).norm.pow
          2).add continuous_const).sqrt fun x => (softDist_pos hε).ne')).aestronglyMeasurable
    · filter_upwards [p.ae_first_ne_second] with x hx
      exact ((hs.tendsto hx).mul (tendsto_softDist_inv hx)).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  refine h1.of_le_mul (c := C) (h2.smul hg.memLp.aestronglyMeasurable) ?_
  filter_upwards [p.ae_first_ne_second] with x hx
  rw [norm_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p.abs_quotient_le hC hx 0) (norm_nonneg _)

/-- **The derivative of a pole times a function.** -/
lemma exists_hasField_quotient (hξ : IsTest ξ) (h0 : ∀ a, ξ (mol.position a) = 0) (c : Fin 3)
    {s : ℝ → R3 → R3 → ℝ} (hs : IsPairFunction s) : ∃ s', IsPairFunction s' ∧
      ∀ (p : Pole mol n) (f h : Config n → F), IsSobolev 1 f → IsSobolev 1 h →
        HasField ξ c f h → HasField ξ c (fun x => p.quotient s 0 x • f x)
          fun x => p.quotient s' 0 x • f x + p.quotient s 0 x • h x := by
  obtain ⟨s', hs', hd⟩ := exists_alongField_quotient (n := n) hξ h0 c hs
  refine ⟨s', hs', fun p f h hf hh hfh => ⟨p.memLp_quotient hs hf,
    (p.memLp_quotient hs' hf).add (p.memLp_quotient hs hh), fun η hη => ?_⟩⟩
  obtain ⟨C, hC⟩ := hs.bounded
  obtain ⟨C', hC'⟩ := hs'.bounded
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsm : ∀ {s : ℝ → R3 → R3 → ℝ}, IsPairFunction s → ∀ k, ContDiff ℝ ∞ (p.quotient s (ε k)) :=
    fun {s} hs k => by
    have h6 : ∀ x, ‖p.first x - p.second x‖ ^ 2 + ε k ^ 2 ≠ 0 := fun x => by
      have := hε k
      positivity
    exact (hs.contDiff (hε k) p.contDiff_first p.contDiff_second).mul
      ((((p.contDiff_first.sub p.contDiff_second).norm_sq ℝ).add contDiff_const).sqrt h6 |>.inv
        fun x => (softDist_pos (hε k)).ne')
  -- integrals against a quotient converge
  have hlim : ∀ {s : ℝ → R3 → R3 → ℝ}, IsPairFunction s → ∀ {θ : Config n → ℝ}, IsTest θ →
      ∀ {v : Config n → F}, IsSobolev 1 v →
      (∀ k, Integrable fun x => θ x • p.quotient s (ε k) x • v x) ∧
        Tendsto (fun k => ∫ x, θ x • p.quotient s (ε k) x • v x) atTop
          (𝓝 (∫ x, θ x • p.quotient s 0 x • v x)) := fun {s} hs {θ} hθ {v} hv => by
    obtain ⟨B, hB⟩ := hs.bounded
    obtain ⟨g, hg, -⟩ := hv
    have h1 := (hg.hardy p.isRelative p.center).1
    have h2 : Integrable fun x => |θ x| * (B * ‖‖p.map x - p.center‖⁻¹ • v x‖) :=
      L2Limit.integrable_smul hθ.memLp.abs (h1.norm.const_mul B)
    have h3 : ∀ k, AEStronglyMeasurable (fun x => θ x • p.quotient s (ε k) x • v x) volume :=
      fun k => hθ.smooth.continuous.aestronglyMeasurable.smul
        ((hsm hs k).continuous.aestronglyMeasurable.smul hg.memLp.aestronglyMeasurable)
    have h4 : ∀ k, ∀ᵐ x, ‖θ x • p.quotient s (ε k) x • v x‖ ≤
        |θ x| * (B * ‖‖p.map x - p.center‖⁻¹ • v x‖) := fun k => by
      filter_upwards [p.ae_first_ne_second] with x hx
      rw [norm_smul, norm_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc B]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p.abs_quotient_le hB hx _)
        (norm_nonneg _)) (norm_nonneg _)
    refine ⟨fun k => h2.mono' (h3 k) (h4 k),
      tendsto_integral_of_dominated_convergence _ h3 h2 h4 ?_⟩
    filter_upwards [p.ae_first_ne_second] with x hx
    exact ((((hs.tendsto hx).mul (tendsto_softDist_inv hx)).comp hε0).smul_const _).const_smul _
  have l1 := (hlim hs (hη.fieldDiv hξ c) hf).2
  obtain ⟨i2, l2⟩ := hlim hs' hη hf
  obtain ⟨i3, l3⟩ := hlim hs hη hh
  have key : ∀ k, ∫ x, fieldDiv ξ c η x • p.quotient s (ε k) x • f x =
      -((∫ x, η x • p.quotient s' (ε k) x • f x) + ∫ x, η x • p.quotient s (ε k) x • h x) := by
    intro k
    have hb : ∀ {s : ℝ → R3 → R3 → ℝ} {B : ℝ}, (∀ ε a b, |s ε a b| ≤ B) → ∀ x,
        |p.quotient s (ε k) x| ≤ |B| * (ε k)⁻¹ := fun {s B} hB x => by
      rw [quotient, abs_mul, abs_of_nonneg (inv_nonneg.2 softDist_nonneg)]
      exact mul_le_mul ((hB _ _ _).trans (le_abs_self _)) (inv_anti₀ (hε k) le_softDist)
        (inv_nonneg.2 softDist_nonneg) (abs_nonneg _)
    have h1 := hfh.smooth_mul hξ (hsm hs k)
      (C := max (|C| * (ε k)⁻¹) (|C'| * (ε k)⁻¹)) (fun x => (hb hC x).trans (le_max_left _ _))
      fun x => by
        rw [hd p _ (hε k)]
        exact (hb hC' x).trans (le_max_right _ _)
    rw [h1.weak η hη]
    simp only [hd p _ (hε k), smul_add]
    rw [integral_add (i2 k) (i3 k)]
  have h1 := tendsto_nhds_unique l1 ((l2.add l3).neg.congr fun k => (key k).symm)
  have j2 := hη.integrable_smul (p.memLp_quotient hs' hf)
  have j3 := hη.integrable_smul (p.memLp_quotient hs hh)
  rw [h1]
  simp only [smul_add]
  rw [integral_add j2 j3]

end Pole

/-- **A pole times a function with many derivatives along the fields.** -/
lemma IsFieldRegular.pole_mul [CompleteSpace F] (hξ : IsTest ξ) (h0 : ∀ a, ξ (mol.position a) = 0)
    (p : Pole mol n) : ∀ {k : ℕ} {f : Config n → F}, IsFieldRegular ξ 1 k f →
      ∀ {s : ℝ → R3 → R3 → ℝ}, IsPairFunction s →
        IsFieldRegular ξ 0 k fun x => p.quotient s 0 x • f x
  | 0, _, h, _, hs => p.memLp_quotient hs h
  | _ + 1, _, h, s, hs => ⟨p.memLp_quotient hs h.1, fun c => by
    obtain ⟨h1, h2, h3⟩ := h.2 c
    obtain ⟨s', hs', hd⟩ := Pole.exists_hasField_quotient (F := F) (n := n) hξ h0 c hs
    exact ⟨_, hd p _ _ h.1 h3.isSobolev h2,
      (h.of_succ.pole_mul hξ h0 p hs').add hξ (h3.pole_mul hξ h0 p hs)⟩⟩

end MolecularGround
