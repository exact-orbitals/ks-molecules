module

public import MolecularGround.Analysis.CurveOperator
public import MolecularGround.Analysis.ContinuationSteps

/-!
# The continuation of the field of an eigenvector along the curve

The steps of `exists_family` apply to the field of `e^F Ψ` at the points `x_p + z σ(x_p)`. The local
problems live on the functions that vanish on small cubes. There the form of the equation is
coercive (`IsBend.isCoerciveOn`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Cutoffs of fields -/

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : EuclideanSpace ℝ ι → ℝ}
  {S : Set (EuclideanSpace ℝ ι)}

/-- The field of `θ u` from the field of `u`. -/
def cutMatrix (θ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    Option (Option ι) → Option (Option ι) → ℂ
  | none, i' => if i' = none then θ x else 0
  | some none, i' => if i' = some none then θ x else 0
  | some (some p), i' => if i' = some (some p) then θ x else
      if i' = some none then ((partialDeriv p θ x : ℝ) : ℂ) else 0

lemma sum_cutMatrix (θ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℂ (Option (Option ι))) :
    matrixAction (cutMatrix θ x) v = jetPoint (θ x • v none) (θ x • v (some none))
      fun p => θ x • v (some (some p)) + partialDeriv p θ x • v (some none) := by
  ext i
  rw [matrixAction_apply]
  rcases i with _ | _ | p
  · rw [jetPoint_none]
    simp [cutMatrix]
  · rw [jetPoint_some_none]
    simp [cutMatrix]
  · rw [jetPoint_some_some, Finset.sum_eq_add (some (some p)) (some none) (by simp)]
    · simp [cutMatrix]
    · intro i _ hi
      simp [cutMatrix, hi.1, hi.2]
    · simp
    · simp

/-- Multiplication by `θ` on the fields. -/
def cutField (θ : EuclideanSpace ℝ ι → ℝ) : JetField ι →L[ℂ] JetField ι :=
  matrixOperator (multiplier volume (cutMatrix θ))

lemma cutField_ae {θ : EuclideanSpace ℝ ι → ℝ} (hθ : IsBoundedSmooth θ) (v : JetField ι) :
    cutField θ v =ᵐ[volume] fun x => jetPoint (θ x • v x none) (θ x • v x (some none))
      fun p => θ x • v x (some (some p)) + partialDeriv p θ x • v x (some none) := by
  have h1 : MemLp (cutMatrix θ) ∞ (volume : Measure (EuclideanSpace ℝ ι)) := by
    obtain ⟨A, hA⟩ := hθ.bounded
    obtain ⟨A', hA'⟩ := hθ.bounded_deriv
    have hm : Measurable (cutMatrix θ) := by
      have h2 : Measurable fun x => ((θ x : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp hθ.smooth.continuous.measurable
      have h3 : ∀ p, Measurable fun x => ((partialDeriv p θ x : ℝ) : ℂ) := fun p =>
        Complex.measurable_ofReal.comp (contDiff_partialDeriv hθ.smooth p).continuous.measurable
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' => ?_
      rcases i with _ | _ | p <;> simp only [cutMatrix] <;> split_ifs <;>
        first | exact h2 | exact h3 _ | exact measurable_const
    refine memLp_top_of_bound hm.aestronglyMeasurable (|A| + |A'|) (ae_of_all _ fun x => ?_)
    have h2 : ‖((θ x : ℝ) : ℂ)‖ ≤ |A| + |A'| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hA x, le_abs_self A, abs_nonneg A']
    have h3 : ∀ p, ‖((partialDeriv p θ x : ℝ) : ℂ)‖ ≤ |A| + |A'| := fun p => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hA' p x, le_abs_self A', abs_nonneg A]
    have h4 : 0 ≤ |A| + |A'| := by positivity
    refine (pi_norm_le_iff_of_nonneg h4).2 fun i => (pi_norm_le_iff_of_nonneg h4).2 fun i' => ?_
    rcases i with _ | _ | p <;> simp only [cutMatrix] <;> split_ifs <;>
      first | exact h2 | exact h3 _ | simpa using h4
  filter_upwards [matrixOperator_ae (multiplier volume (cutMatrix θ)) v, multiplier_ae h1]
    with x h2 h3
  rw [cutField, h2, h3, sum_cutMatrix]

lemma cutField_mem {θ : EuclideanSpace ℝ ι → ℝ} (hθ : IsBoundedSmooth θ) {v : JetField ι}
    (hv : v ∈ jetSpace q S) : cutField θ v ∈ jetSpace q S := by
  have h1 := hv.1.mul hθ
  refine mem_jetSpace_of_ae h1 (hv.2.2.mono fun x hx hxS => ?_) ?_
  · rw [hx hxS, smul_zero]
  · filter_upwards [cutField_ae hθ v, hv.2.1] with x h2 h3
    rw [h2, h3, smul_comm]
    rfl

lemma sum_cutField {κ : Type*} [Fintype κ] {θ : κ → EuclideanSpace ℝ ι → ℝ}
    (hθ : ∀ m, IsBoundedSmooth (θ m)) (h1 : ∀ x, ∑ m, θ m x = 1) (v : JetField ι) :
    ∑ m, cutField (θ m) v = v := by
  refine Lp.ext ?_
  have h2 : ∀ᵐ x, ∀ m, cutField (θ m) v x = jetPoint (θ m x • v x none) (θ m x • v x (some none))
      fun p => θ m x • v x (some (some p)) + partialDeriv p (θ m) x • v x (some none) :=
    ae_all_iff.2 fun m => cutField_ae (hθ m) v
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun m => cutField (θ m) v, h2] with x h3 h4
  have h5 : ∀ p, ∑ m, partialDeriv p (θ m) x = 0 := fun p => by
    rw [← partialDeriv_sum (fun m _ => (hθ m).smooth.differentiable (by simp) x), funext h1]
    simp [partialDeriv]
  rw [h3]
  ext i
  simp only [Finset.sum_apply, h4, WithLp.ofLp_sum]
  rcases i with _ | _ | p
  · simp only [jetPoint_none]
    rw [← Finset.sum_smul, h1, one_smul]
  · simp only [jetPoint_some_none]
    rw [← Finset.sum_smul, h1, one_smul]
  · simp only [jetPoint_some_some]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, h1, h5, one_smul, zero_smul,
      add_zero]

end Cut

/-! ## The local problems -/

section Local

variable {mol : Molecule} {n : ℕ} {E C L Y T ρ r₁ D r : ℝ} {a b : ℝ → ℝ}

/-- The curve in real coordinates. -/
def bendMap (a b : ℝ → ℝ) (s t y : ℝ) : ℝ := y + s * a y + t * b y

lemma IsBend.contDiff_bendMap (h : IsBend C L Y T ρ r₁ a b) (s t : ℝ) :
    ContDiff ℝ ∞ (bendMap a b s t) :=
  (contDiff_id.add (contDiff_const.mul h.smooth_left)).add (contDiff_const.mul h.smooth_right)

lemma IsBend.deriv_bendMap (h : IsBend C L Y T ρ r₁ a b) (s t y : ℝ) :
    deriv (bendMap a b s t) y = 1 + s * deriv a y + t * deriv b y ∧
      deriv (deriv (bendMap a b s t)) y = s * deriv (deriv a) y + t * deriv (deriv b) y := by
  have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ y, HasDerivAt f (deriv f y) y := fun hf y =>
    (hf.differentiable (by simp) y).hasDerivAt
  have h2 : deriv (bendMap a b s t) = fun y => 1 + s * deriv a y + t * deriv b y := funext fun y =>
    (((hasDerivAt_id y).add ((hd h.smooth_left y).const_mul s)).add
      ((hd h.smooth_right y).const_mul t)).deriv
  refine ⟨by rw [h2], ?_⟩
  rw [h2]
  have h3 := ((hd (h1 h.smooth_left) y).const_mul s).const_add 1 |>.add
    ((hd (h1 h.smooth_right) y).const_mul t)
  exact h3.deriv

lemma IsBend.isStretch (h : IsBend C L Y T ρ r₁ a b) {s t : ℝ} (hs : |s| ≤ ρ) (ht : |t| ≤ r₁) :
    IsStretch (bendMap a b s t) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (h.abs_deriv_le 0)
  have h1 : ∀ y, |s * deriv a y + t * deriv b y| ≤ 1 / 2 := fun y => by
    have h2 : |s * deriv a y| ≤ ρ * C := by
      rw [abs_mul, abs_of_nonneg (h.deriv_nonneg y)]
      exact mul_le_mul hs (h.deriv_le y) (h.deriv_nonneg y) ((abs_nonneg _).trans hs)
    have h3 : |t * deriv b y| ≤ r₁ * L := by
      rw [abs_mul]
      exact mul_le_mul ht (h.abs_deriv_le y) (abs_nonneg _) ((abs_nonneg _).trans ht)
    have h4 := h.small
    have h5 : 1 ≤ (1 + C * T) ^ 2 := by
      have := mul_nonneg h.C_nonneg h.T_nonneg
      nlinarith
    have h6 := abs_add_le (s * deriv a y) (t * deriv b y)
    have h7 : 0 ≤ ρ * C + r₁ * L := by
      linarith [abs_nonneg (s * deriv a y), abs_nonneg (t * deriv b y)]
    nlinarith
  refine ⟨h.contDiff_bendMap s t, fun y => ?_, fun y => ?_⟩ <;> rw [(h.deriv_bendMap s t y).1] <;>
    linarith [abs_le.1 (h1 y)]

/-- **The local problems are coercive.** The bound of the coefficients decides how small the cubes
must be. -/
lemma IsBend.isCoerciveOn (h : IsBend C L Y T ρ r₁ a b) {M : ℝ} (hM : 1 ≤ M) {w : ℂ × ℂ}
    (hw : w ∈ bendDomain T ρ r₁)
    (hMw : ‖curveTurn (C * T)‖ ≤ M ∧ ‖(E : ℂ)‖ ≤ M ∧
      ∀ x : Config n, (∀ p, ‖(bentSpeed a b w (x p) ^ 2)⁻¹‖ ≤ M) ∧
      (∀ p, ‖bentSecond a b w (x p) / bentSpeed a b w (x p)‖ ≤ M) ∧
      (∀ p, |partialDeriv p (fun x => r * roundLength x) x| ≤ M) ∧
      ‖mol.complexEnergy (fun p => bentPoint a b w (x p)) / mol.nearness x‖ ≤ M)
    {A : ℝ} (hA : IsHardyWeight (mol.nearness : Config n → ℝ) A) {c α δ : ℝ}
    (hc : c = 1 / (32 * (1 + C * T) ^ 4)) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hsmall : α * A + ((1 / α + 1 + Fintype.card (Fin n × Fin 3)) * M ^ 4 +
      4 * Fintype.card (Fin n × Fin 3) / c * M ^ 6) * δ ≤ c / 8)
    {S : Set (Config n)} (hS : ∀ v ∈ jetSpace (mol.nearness : Config n → ℝ) S,
      ∫ x, ‖v x (some none)‖ ^ 2 ≤ δ * ∑ p, ∫ x, ‖v x (some (some p))‖ ^ 2) :
    IsCoerciveOn (jetSpace (mol.nearness : Config n → ℝ) S) (curveTurn (C * T))
      (matrixOperator (multiplier volume (bentMatrix mol E r a b w))) := by
  have hκ : 0 ≤ C * T := mul_nonneg h.C_nonneg h.T_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hL : MemLp (bentMatrix mol E r a b w : Config n → _) ∞ volume :=
    memLp_top_of_bound
      (measurable_bentMatrix mol E r h.smooth_left h.smooth_right w).aestronglyMeasurable
      ((1 + Fintype.card (Fin n × Fin 3)) * M ^ 3) (ae_of_all _ fun x =>
        norm_formMatrix_le hM (hMw.2.2 x).1 (hMw.2.2 x).2.1 (hMw.2.2 x).2.2.1 (hMw.2.2 x).2.2.2
          hMw.2.1)
  refine isCoerciveOn_jetSpace hA hδ hS (a := α) (b := (1 / α + 1 + Fintype.card (Fin n × Fin 3)) *
    M ^ 4 + 4 * Fintype.card (Fin n × Fin 3) / c * M ^ 6) (c := c / 4) (by positivity) hα.le
    (by positivity) (by linarith) ?_
  filter_upwards [multiplier_ae hL] with x hx v
  rw [hx]
  refine le_re_formMatrix hM hc0 hα hMw.1 (hMw.2.2 x).1 (hMw.2.2 x).2.1 (hMw.2.2 x).2.2.1
    (hMw.2.2 x).2.2.2 hMw.2.1 (fun p => ?_) v
  rw [hc]
  exact (h.isTame_speed hw (x p)).le_re_inv

end Local

/-! ## The field at real parameters -/

section Real

variable {mol : Molecule} {n : ℕ} {E C L Y T ρ r₁ r B : ℝ} {a b σ : ℝ → ℝ} {Ψ : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

/-- The field of `e^F Ψ(Φ x)` with `F = r √(1 + |x|²)`. -/
def stretchedField (mol : Molecule) (r : ℝ) (Ψ : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ)
    (H : ℝ → ℝ) (x : Config n) : EuclideanSpace ℂ (Option (Option (Fin n × Fin 3))) :=
  jetPoint (mol.nearness x • Real.exp (r * roundLength x) • Ψ (stretchAll H x))
    (Real.exp (r * roundLength x) • Ψ (stretchAll H x))
    fun p => weightedGradient (fun x => r * roundLength x) (fun x => Ψ (stretchAll H x))
      (stretchedGradient H g) p x

/-- The function `Ψ`, its gradient, and the decay at the rate `r`. -/
structure HasDecay (r : ℝ) (Ψ : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) : Prop where
  nonneg : 0 ≤ r
  hasH1Gradient : HasH1Gradient Ψ g
  memLp : MemLp (fun x => Real.exp (r * roundLength x) • Ψ x) 2 volume
  memLp_gradient : ∀ p, MemLp (fun x => Real.exp (r * roundLength x) • g p x) 2 volume

lemma HasDecay.exists_field (hΨ : HasDecay r Ψ g) {H : ℝ → ℝ} (h : IsStretch H)
    (hB : ∀ s, |H s - s| ≤ B) : ∃ v : JetField (Fin n × Fin 3),
      v =ᵐ[volume] stretchedField mol r Ψ g H ∧ v ∈ jetSpace (mol.nearness : Config n → ℝ) ∅ := by
  obtain ⟨A, hA⟩ := exists_isHardyWeight_nearness mol n
  have h1 := h.hasH1Gradient_weighted hB hΨ.nonneg hΨ.hasH1Gradient hΨ.memLp hΨ.memLp_gradient
  obtain ⟨v, hv⟩ := hA.exists_jet h1
  exact ⟨v, hv, mem_jetSpace_of_ae h1 (ae_of_all _ fun x hx => False.elim hx) hv⟩

/-- The field depends on `H` only through the values and the first derivatives. -/
lemma stretchedField_congr {H H' : ℝ → ℝ} {x : Config n} (h : ∀ p, H (x p) = H' (x p)) :
    stretchedField mol r Ψ g H x none = stretchedField mol r Ψ g H' x none ∧
      stretchedField mol r Ψ g H x (some none) = stretchedField mol r Ψ g H' x (some none) ∧
      ((∀ p, deriv H (x p) = deriv H' (x p)) →
        stretchedField mol r Ψ g H x = stretchedField mol r Ψ g H' x) := by
  have h1 : stretchAll H x = stretchAll H' x := by
    ext p
    exact h p
  refine ⟨?_, ?_, fun h2 => ?_⟩ <;>
    simp only [stretchedField, weightedGradient, stretchedGradient, jetPoint_none,
      jetPoint_some_none, h1]
  simp only [h2]

/-- **The equation for real parameters.** -/
lemma IsBend.inner_field_eq_zero (h : IsBend C L Y T ρ r₁ a b)
    (hY : ∀ b k, |mol.position b k| ≤ Y) (hΨ : HasDecay r Ψ g)
    (heq : ∀ η : Config n → ℝ, IsTest η → ∫ x, (mol.hamiltonian η x - E * η x) • Ψ x = 0)
    {s t : ℝ} (hst : ((s : ℂ), (t : ℂ)) ∈ bendDomain T ρ r₁) (hs : |s| ≤ ρ) (ht : |t| ≤ r₁)
    {K : ℝ} (hK : ∀ x : Config n, ‖bentMatrix mol E r a b (s, t) x‖ ≤ K)
    {v : JetField (Fin n × Fin 3)} (hv : v =ᵐ[volume] stretchedField mol r Ψ g (bendMap a b s t))
    {S : Set (Config n)} {φ : JetField (Fin n × Fin 3)}
    (hφ : φ ∈ jetSpace (mol.nearness : Config n → ℝ) S) :
    ⟪φ, matrixOperator (multiplier volume (bentMatrix mol E r a b (s, t))) v⟫_ℂ = 0 := by
  obtain ⟨A, hA⟩ := exists_isHardyWeight_nearness mol n
  have hL : MemLp (bentMatrix mol E r a b (s, t) : Config n → _) ∞ volume :=
    memLp_top_of_bound
      (measurable_bentMatrix mol E r h.smooth_left h.smooth_right _).aestronglyMeasurable
      K (ae_of_all _ hK)
  have hpt : ∀ y : ℝ, bentPoint a b (s, t) y = ((bendMap a b s t y : ℝ) : ℂ) := fun y => by
    simp only [bentPoint, bendMap]
    push_cast
    ring
  have hsp : ∀ y : ℝ, bentSpeed a b (s, t) y = ((deriv (bendMap a b s t) y : ℝ) : ℂ) := fun y => by
    rw [(h.deriv_bendMap s t y).1, bentSpeed]
    push_cast
    ring
  have hse : ∀ y : ℝ, bentSecond a b (s, t) y = ((deriv (deriv (bendMap a b s t)) y : ℝ) : ℂ) :=
    fun y => by
      rw [(h.deriv_bendMap s t y).2, bentSecond]
      push_cast
      ring
  refine (h.isStretch hs ht).inner_matrixOperator_eq_zero hΨ.hasH1Gradient heq hA
    (w := fun x => mol.complexEnergy (fun p => bentPoint a b (s, t) (x p)) / mol.nearness x)
    (fun x => ?_) ((multiplier_ae hL).trans (ae_of_all _ fun x => ?_)) hv hφ
  · have h1 : mol.complexEnergy (fun p => bentPoint a b (s, t) (x p)) =
        mol.coulombEnergy (stretchAll (bendMap a b s t) x) := by
      rw [← complexEnergy_ofReal]
      exact congrArg _ (funext fun p => hpt _)
    rcases eq_or_ne (mol.nearness x) 0 with h2 | h2
    · have h3 := (h.complexEnergy mol hY x).2 _ hst
      rw [h2, mul_zero, norm_le_zero_iff, h1] at h3
      rw [h2, Complex.ofReal_zero, mul_zero, h3]
    · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 h2), h1]
  · simp only [bentMatrix, hsp, hse]

/-- The operator is holomorphic in the parameters. -/
lemma IsBend.differentiableOn_operator (h : IsBend C L Y T ρ r₁ a b)
    (hY : ∀ b k, |mol.position b k| ≤ Y) {K : ℝ}
    (hK : ∀ w ∈ bendDomain T ρ r₁, ∀ x : Config n, ‖bentMatrix mol E r a b w x‖ ≤ K)
    {f : ℂ → ℂ × ℂ} (hf : Differentiable ℂ f) {O : Set ℂ} (hO : IsOpen O)
    (hfO : MapsTo f O (bendDomain T ρ r₁)) :
    DifferentiableOn ℂ (fun z => matrixOperator
      (multiplier (volume : Measure (Config n)) (bentMatrix mol E r a b (f z)))) O := by
  have h1 := (differentiableOn_multiplier (μ := (volume : Measure (Config n))) hO
    (B := fun z => bentMatrix mol E r a b (f z)) (C := K)
    (fun z _ => (measurable_bentMatrix mol E r h.smooth_left h.smooth_right _).aestronglyMeasurable)
    (fun x => (differentiableOn_bentMatrix h mol E r hY x).comp hf.differentiableOn hfO)
    fun z hz x => hK _ (hfO hz) x).1
  exact matrixOperator.differentiable.comp_differentiableOn h1

/-- The set where the local functions vanish. -/
def holes {ι : Type*} (χ : ℝ → ℝ) : Set (EuclideanSpace ℝ ι) := {x | ∀ p, χ (x p) = 0}

/-- The local solutions agree with the field where the cutoff is not zero. -/
private lemma cutField_field_eq {χ : ℝ → ℝ} {θ : Config n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hθ : IsBoundedSmooth θ) (h1 : ∀ x, θ x ≠ 0 → ∀ p, χ =ᶠ[𝓝 (x p)] fun _ => 1) {s t : ℝ}
    {v v' : JetField (Fin n × Fin 3)}
    (hv : v =ᵐ[volume] stretchedField mol r Ψ g (bendMap σ (fun y => χ y * σ y) s t))
    (hv' : v' =ᵐ[volume] stretchedField mol r Ψ g (bendMap σ 0 (s + t) 0)) :
    cutField θ v = cutField θ v' := by
  refine Lp.ext ?_
  filter_upwards [cutField_ae hθ v, cutField_ae hθ v', hv, hv'] with x h2 h3 h4 h5
  rw [h2, h3, h4, h5]
  have h6 : ∀ y, χ y = 1 → bendMap σ (fun y => χ y * σ y) s t y = bendMap σ 0 (s + t) 0 y := by
    intro y hy
    simp only [bendMap, hy, Pi.zero_apply]
    ring
  by_cases hx : θ x = 0
  · by_cases hd : ∀ p, partialDeriv p θ x = 0
    · simp only [hx, hd, zero_smul, add_zero]
    · have h7 : ∀ p, χ (x p) = 1 := by
        intro p
        by_contra hp
        refine hd fun q => ?_
        have h8 : θ =ᶠ[𝓝 x] fun _ => 0 := by
          have hc : Continuous fun y : Config n => χ (y p) :=
            hχ.continuous.comp (EuclideanSpace.proj p : Config n →L[ℝ] ℝ).continuous
          filter_upwards [hc.continuousAt.eventually_ne hp] with y hy
          by_contra h9
          exact hy (h1 y h9 p).self_of_nhds
        rw [partialDeriv, h8.fderiv_eq]
        simp
      rw [(stretchedField_congr fun p => h6 _ (h7 p)).2.1]
      simp only [hx, zero_smul]
  · have h7 := h1 x hx
    rw [(stretchedField_congr fun p => h6 _ (h7 p).self_of_nhds).2.2 fun p =>
      Filter.EventuallyEq.deriv_eq ((h7 p).mono fun y hy => h6 y hy)]

/-- **The steps along the curve.** -/
theorem isContinuationProblem_curve {N : ℕ} {χ : Fin N → ℝ → ℝ} {θ : Fin N → Config n → ℝ}
    {ε L₀ N₀ K : ℝ} (hc : IsSmallCubes ε L₀ χ θ)
    (hb : ∀ m, IsBend C L Y T ρ r₁ σ fun y => χ m y * σ y) (h0 : IsBend C L Y T ρ r₁ σ 0)
    (hρ : 0 < ρ) (hr₁ : 0 < r₁) (hσ : ∀ s, |σ s| ≤ N₀) (hY : ∀ b k, |mol.position b k| ≤ Y)
    (hΨ : HasDecay r Ψ g)
    (heq : ∀ η : Config n → ℝ, IsTest η → ∫ x, (mol.hamiltonian η x - E * η x) • Ψ x = 0)
    (hK : ∀ m, ∀ w ∈ bendDomain T ρ r₁, ∀ x : Config n,
      ‖bentMatrix mol E r σ (fun y => χ m y * σ y) w x‖ ≤ K)
    (hco : ∀ m, ∀ w ∈ bendDomain T ρ r₁,
      IsCoerciveOn (jetSpace (mol.nearness : Config n → ℝ) (holes (χ m))) (curveTurn (C * T))
        (matrixOperator (multiplier volume (bentMatrix mol E r σ (fun y => χ m y * σ y) w))))
    {W : ℝ → JetField (Fin n × Fin 3)}
    (hW : ∀ s, |s| < ρ → W s =ᵐ[volume] stretchedField mol r Ψ g (bendMap σ 0 s 0) ∧
      W s ∈ jetSpace (mol.nearness : Config n → ℝ) ∅) :
    IsContinuationProblem (jetSpace (mol.nearness : Config n → ℝ) ∅)
      (fun m => jetSpace (mol.nearness : Config n → ℝ) (holes (χ m))) (curveTurn (C * T))
      (stadium ρ (-Complex.I) T) r₁
      (fun m z ζ => matrixOperator
        (multiplier volume (bentMatrix mol E r σ (fun y => χ m y * σ y) (z, ζ))))
      (fun m => cutField (θ m)) W where
  isClosed m := isClosed_jetSpace
  le m := jetSpace_mono (empty_subset _)
  coercive m z hz ζ hζ := hco m _ ⟨hz, hζ⟩
  differentiable_left m ζ hζ := (hb m).differentiableOn_operator hY (hK m) (f := fun z => (z, ζ))
    (differentiable_id.prodMk (differentiable_const ζ)) isOpen_stadium fun _ hz => ⟨hz, hζ⟩
  differentiable_right m z hz := (hb m).differentiableOn_operator hY (hK m) (f := fun ζ => (z, ζ))
    ((differentiable_const z).prodMk differentiable_id) isOpen_ball fun _ hζ => ⟨hz, hζ⟩
  partition v _ := sum_cutField hc.isBoundedSmooth hc.sum_eq_one v
  mapsTo m v hv := cutField_mem (hc.isBoundedSmooth m) hv
  real := by
    refine ⟨min ρ r₁ / 2, by positivity, fun s hs => ?_⟩
    have hm1 := min_le_left ρ r₁
    have hm2 := min_le_right ρ r₁
    have hm0 : 0 < min ρ r₁ := lt_min hρ hr₁
    have hs1 : |s| < ρ := by linarith
    refine ⟨(hW s hs1).2, fun t ht m => ?_⟩
    have ht1 : |t| < r₁ := by linarith
    have hst : |s + t| < ρ := (abs_add_le s t).trans_lt (by linarith)
    have hdom : ((s : ℂ), (t : ℂ)) ∈ bendDomain T ρ r₁ := by
      refine ⟨mem_stadium (s := 0) le_rfl h0.T_nonneg ?_, ?_⟩
      · simpa using hs1
      · simpa using ht1
    have hN₀ : 0 ≤ N₀ := (abs_nonneg _).trans (hσ 0)
    obtain ⟨v, hv, hvJ⟩ := hΨ.exists_field (mol := mol) ((hb m).isStretch hs1.le ht1.le)
      (B := |s| * N₀ + |t| * (L₀ * N₀)) fun y => by
        have h1 := (hc.bounded m y).1
        have h2 : bendMap σ (fun y => χ m y * σ y) s t y - y = s * σ y + t * (χ m y * σ y) := by
          rw [bendMap]
          ring
        rw [h2]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hσ y) (abs_nonneg _)
        · rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (hσ y) (abs_nonneg _)
            ((abs_nonneg _).trans h1)) (abs_nonneg _)
    refine ⟨v, ?_, fun φ hφ => (hb m).inner_field_eq_zero hY hΨ heq hdom hs1.le ht1.le
      (hK m _ hdom) hv hφ, cutField_field_eq (hc.smooth m) (hc.isBoundedSmooth m) (hc.eq_one m) hv
      (hW _ hst).1⟩
    have h1 := Submodule.sub_mem _ hvJ (hW s hs1).2
    refine ⟨h1.1, h1.2.1, ?_⟩
    filter_upwards [Lp.coeFn_sub v (W s), hv, (hW s hs1).1] with x h2 h3 h4 hx
    rw [h2, Pi.sub_apply, PiLp.sub_apply, h3, h4, (stretchedField_congr fun p => ?_).2.1, sub_self]
    simp only [bendMap, hx p, Pi.zero_apply]
    ring

end Real

end MolecularGround
