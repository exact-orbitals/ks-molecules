module

public import MolecularGround.Analysis.CurveFields
public import MolecularGround.Analysis.StateLength

/-!
# The continued field: decay and equation

The fields of `exists_curve_fields` for different rates belong to one function
(`cutField_decay_eq`), so this function decays at every rate below `D`. It solves the equation in
the coordinates of the curve (`IsBend.integral_equation`), because the equation is holomorphic in
the parameter and holds for small real parameters.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {E D C Y T ρ r : ℝ} {σ : ℝ → ℝ} {Ψ : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

/-- The inverse of the weight. -/
def decayFactor (r : ℝ) (x : Config n) : ℝ := Real.exp (-(r * roundLength x))

lemma partialDeriv_decayFactor (r : ℝ) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (decayFactor r) x =
      -(partialDeriv p (fun x => r * roundLength x) x * decayFactor r x) := by
  have h1 := (contDiff_mul_roundLength (n := n) r).differentiable (by simp) x
  have h2 : partialDeriv p (fun x : Config n => -(r * roundLength x)) x =
      -partialDeriv p (fun x => r * roundLength x) x := by
    simp [partialDeriv, fderiv_fun_neg]
  have h3 := partialDeriv_exp (a := fun x : Config n => -(r * roundLength x)) h1.neg p
  unfold decayFactor
  rw [h3, h2]
  ring

lemma isBoundedSmooth_decayFactor (hr : 0 ≤ r) :
    IsBoundedSmooth (decayFactor r : Config n → ℝ) := by
  have h1 : ∀ x : Config n, 0 ≤ decayFactor r x ∧ decayFactor r x ≤ 1 := fun x =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
      have := mul_nonneg hr (roundLength_pos x).le
      linarith)⟩
  refine ⟨(contDiff_mul_roundLength r).neg.exp, ⟨1, fun x => ?_⟩, ⟨r, fun p x => ?_⟩⟩
  · rw [abs_of_nonneg (h1 x).1]
    exact (h1 x).2
  · have h2 : partialDeriv p (fun x => r * roundLength x) x = r * partialDeriv p roundLength x :=
      partialDeriv_const_mul contDiff_roundLength r p x
    rw [partialDeriv_decayFactor, abs_neg, abs_mul, h2, abs_mul, abs_of_nonneg hr,
      abs_of_nonneg (h1 x).1]
    refine (mul_le_of_le_one_right (mul_nonneg hr (abs_nonneg _)) (h1 x).2).trans ?_
    exact mul_le_of_le_one_right hr (abs_partialDeriv_roundLength_le p x)

/-- **One function for all rates.** -/
lemma cutField_decay_eq (hr : 0 ≤ r) (hρ : 0 < ρ) (hT : 0 ≤ T)
    {u u' : ℂ → JetField (Fin n × Fin 3)}
    (hu : DifferentiableOn ℂ u (stadium ρ (-Complex.I) T))
    (hu' : DifferentiableOn ℂ u' (stadium ρ (-Complex.I) T))
    (h : ∀ᶠ s : ℝ in 𝓝 0, u s =ᵐ[volume] stretchedField mol r Ψ g (bendMap σ 0 s 0))
    (h' : ∀ᶠ s : ℝ in 𝓝 0, u' s =ᵐ[volume] stretchedField mol 0 Ψ g (bendMap σ 0 s 0)) :
    EqOn (fun z => cutField (decayFactor r) (u z)) u' (stadium ρ (-Complex.I) T) := by
  refine eqOn_of_eventually_real isOpen_stadium convex_stadium
    (mem_stadium le_rfl hT (by simpa using hρ))
    ((cutField _).differentiable.comp_differentiableOn hu) hu' ?_
  filter_upwards [h, h'] with s hs hs'
  refine Lp.ext ?_
  filter_upwards [cutField_ae (isBoundedSmooth_decayFactor hr) (u s), hs, hs'] with x h1 h2 h3
  have h4 : decayFactor r x * Real.exp (r * roundLength x) = 1 := by
    rw [decayFactor, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : ∀ a : ℂ, decayFactor r x • Real.exp (r * roundLength x) • a = a := fun a => by
    rw [smul_smul, h4, one_smul]
  have h6 : ∀ p, partialDeriv p (fun _ : Config n => (0 : ℝ)) x = 0 := fun p => by
    simp [partialDeriv]
  rw [h1, h2, h3]
  simp only [stretchedField, weightedGradient, jetPoint_none, jetPoint_some_none,
    jetPoint_some_some, zero_mul, Real.exp_zero, one_smul, h5, h6, zero_smul, add_zero,
    partialDeriv_decayFactor]
  congr 1
  · rw [smul_comm, h5]
  · funext p
    rw [neg_smul, mul_smul, h5]
    module

/-- The decay of the function and of its gradient. -/
lemma memLp_of_cutField (hr : 0 ≤ r) {v v' : JetField (Fin n × Fin 3)}
    (h : cutField (decayFactor r) v = v') :
    (v =ᵐ[volume] fun x => jetPoint (Real.exp (r * roundLength x) • v' x none)
      (Real.exp (r * roundLength x) • v' x (some none))
      fun p => Real.exp (r * roundLength x) • (v' x (some (some p)) +
        partialDeriv p (fun x => r * roundLength x) x • v' x (some none))) ∧
    ∀ i, MemLp (fun x => Real.exp (r * roundLength x) • v' x i) 2 volume := by
  have h4 : ∀ x : Config n, Real.exp (r * roundLength x) * decayFactor r x = 1 := fun x => by
    rw [decayFactor, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : ∀ (x : Config n) (a : ℂ), Real.exp (r * roundLength x) • decayFactor r x • a = a :=
    fun x a => by rw [smul_smul, h4, one_smul]
  have h1 : v =ᵐ[volume] fun x => jetPoint (Real.exp (r * roundLength x) • v' x none)
      (Real.exp (r * roundLength x) • v' x (some none))
      fun p => Real.exp (r * roundLength x) • (v' x (some (some p)) +
        partialDeriv p (fun x => r * roundLength x) x • v' x (some none)) := by
    rw [← h]
    filter_upwards [cutField_ae (isBoundedSmooth_decayFactor hr) v] with x h2
    rw [h2]
    ext i
    rcases i with _ | _ | p
    · simp only [jetPoint_none, h5]
    · simp only [jetPoint_some_none, h5]
    · simp only [jetPoint_some_some, jetPoint_some_none, partialDeriv_decayFactor]
      rw [neg_smul, mul_smul, neg_add_cancel_right, h5]
  refine ⟨h1, fun i => ?_⟩
  rcases i with _ | _ | p
  · refine (memLp_component none v).ae_eq (h1.mono fun x hx => ?_)
    simp only [hx, jetPoint_none]
  · refine (memLp_component (some none) v).ae_eq (h1.mono fun x hx => ?_)
    simp only [hx, jetPoint_some_none]
  · have h2 := memLp_partialDeriv_mul_roundLength hr p (memLp_component (some none) v)
    refine ((memLp_component (some (some p)) v).sub h2).ae_eq (h1.mono fun x hx => ?_)
    simp only [Pi.sub_apply, hx, jetPoint_some_some, jetPoint_some_none]
    module

/-- The form of the matrix at one configuration. -/
lemma IsBend.sum_bentMatrix (h : IsBend C 0 Y T ρ 1 σ 0) (hY : ∀ b k, |mol.position b k| ≤ Y)
    {w : ℂ × ℂ} (hw : w ∈ bendDomain T ρ 1) (x : Config n) (a c : ℂ)
    (b d : Fin n × Fin 3 → ℂ) :
    ∑ i, star (jetPoint (mol.nearness x • star a) (star a) (fun p => star (b p)) i) *
      ∑ j, bentMatrix mol E 0 σ 0 w x i j * jetPoint (mol.nearness x • c) c d j =
    ∑ p, (2 * bentSpeed σ 0 w (x p) ^ 2)⁻¹ *
        ((b p - bentSecond σ 0 w (x p) / bentSpeed σ 0 w (x p) * a) * d p) +
      (mol.complexEnergy (fun p => bentPoint σ 0 w (x p)) - E) * (a * c) := by
  have h6 : ∀ p, partialDeriv p (fun _ : Config n => (0 : ℝ)) x = 0 := fun p => by
    simp [partialDeriv]
  have h7 : mol.complexEnergy (fun p => bentPoint σ 0 w (x p)) / mol.nearness x *
      mol.nearness x = mol.complexEnergy (fun p => bentPoint σ 0 w (x p)) := by
    rcases eq_or_ne (mol.nearness x) 0 with h8 | h8
    · have h9 := (h.complexEnergy mol hY x).2 _ hw
      rw [h8, mul_zero, norm_le_zero_iff] at h9
      rw [h9, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 h8)
  rw [bentMatrix, sum_formMatrix]
  simp only [jetPoint_none, jetPoint_some_none, jetPoint_some_some, star_star, h6,
    Complex.ofReal_zero, zero_sub, zero_mul, sub_zero, Complex.real_smul]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_inv]
    ring
  · linear_combination (a * c) * h7

/-- **The equation on the curve.** -/
lemma IsBend.integral_equation (h : IsBend C 0 Y T ρ 1 σ 0) (hρ : 0 < ρ)
    (hY : ∀ b k, |mol.position b k| ≤ Y) (hΨ : HasDecay 0 Ψ g)
    (heq : ∀ η : Config n → ℝ, IsTest η → ∫ x, (mol.hamiltonian η x - E * η x) • Ψ x = 0)
    {u : ℂ → JetField (Fin n × Fin 3)} (hu : DifferentiableOn ℂ u (stadium ρ (-Complex.I) T))
    (hmem : ∀ z ∈ stadium ρ (-Complex.I) T, u z ∈ jetSpace (mol.nearness : Config n → ℝ) ∅)
    (hreal : ∀ᶠ s : ℝ in 𝓝 0, u s =ᵐ[volume] stretchedField mol 0 Ψ g (bendMap σ 0 s 0))
    {η : Config n → ℝ} (hη : IsTest η) {z : ℂ} (hz : z ∈ stadium ρ (-Complex.I) T) :
    ∫ x, (∑ p, (2 * bentSpeed σ 0 (z, 0) (x p) ^ 2)⁻¹ *
        ((partialDeriv p η x - bentSecond σ 0 (z, 0) (x p) / bentSpeed σ 0 (z, 0) (x p) * η x) *
          u z x (some (some p))) +
      (mol.complexEnergy (fun p => bentPoint σ 0 (z, 0) (x p)) - E) *
        (η x * u z x (some none))) = 0 := by
  obtain ⟨A, hA⟩ := exists_isHardyWeight_nearness mol n
  obtain ⟨M, hM, hcoef⟩ := exists_coefficient_bound mol n E C Y T 0
  have hK : ∀ w ∈ bendDomain T ρ 1, ∀ x : Config n, ‖bentMatrix mol E 0 σ 0 w x‖ ≤
      (1 + Fintype.card (Fin n × Fin 3)) * M ^ 3 := fun w hw x => by
    obtain ⟨-, hE, hx⟩ := hcoef 0 ρ 1 0 _ _ h hY le_rfl le_rfl w hw
    exact norm_formMatrix_le hM (hx x).1 (hx x).2.1 (hx x).2.2.1 (hx x).2.2.2 hE
  have hη1 : HasH1Gradient (fun x => (η x : ℂ)) fun p x => ((partialDeriv p η x : ℝ) : ℂ) :=
    hη.hasH1Gradient.ofReal
  obtain ⟨φ, hφ⟩ := hA.exists_jet hη1
  have hφS : φ ∈ jetSpace (mol.nearness : Config n → ℝ) ∅ :=
    mem_jetSpace_of_ae hη1 (ae_of_all _ fun x hx => False.elim hx) hφ
  have h0 : ∀ y ∈ stadium ρ (-Complex.I) T, ((y, 0) : ℂ × ℂ) ∈ bendDomain T ρ 1 := fun y hy =>
    ⟨hy, mem_ball_self one_pos⟩
  have h1 : EqOn (fun z => ⟪φ, matrixOperator (multiplier volume (bentMatrix mol E 0 σ 0 (z, 0)))
      (u z)⟫_ℂ) (fun _ => 0) (stadium ρ (-Complex.I) T) := by
    refine eqOn_of_eventually_real isOpen_stadium convex_stadium
      (mem_stadium le_rfl h.T_nonneg (by simpa using hρ)) ?_ (differentiableOn_const _) ?_
    · exact (innerSL ℂ φ).differentiable.comp_differentiableOn
        ((h.differentiableOn_operator hY hK (f := fun z => (z, 0))
          (differentiable_id.prodMk (differentiable_const _)) isOpen_stadium h0).clm_apply hu)
    · have h2 : ∀ᶠ s : ℝ in 𝓝 0, |s| < ρ := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds hρ)
      filter_upwards [hreal, h2] with s hs hs1
      have h3 := h.inner_field_eq_zero hY hΨ heq (s := s) (t := 0)
        (by simpa using h0 s (mem_stadium le_rfl h.T_nonneg (by simpa using hs1))) hs1.le (by simp)
        (fun x => hK _ (by simpa using h0 s (mem_stadium le_rfl h.T_nonneg (by simpa using hs1))) x)
        hs hφS
      simpa using h3
  have h2 := h1 hz
  dsimp only at h2
  rw [inner_matrixOperator] at h2
  refine Eq.trans (integral_congr_ae ?_) h2
  have hL : MemLp (bentMatrix mol E 0 σ 0 (z, 0) : Config n → _) ∞ volume :=
    memLp_top_of_bound
      (measurable_bentMatrix mol E 0 h.smooth_left h.smooth_right _).aestronglyMeasurable
      _ (ae_of_all _ (hK _ (h0 z hz)))
  filter_upwards [multiplier_ae hL, hφ, (hmem z hz).2.1] with x h3 h4 h5
  have h6 : u z x = jetPoint (mol.nearness x • u z x (some none)) (u z x (some none))
      fun p => u z x (some (some p)) := by
    ext i
    rcases i with _ | _ | p <;> simp [h5]
  have h7 := h.sum_bentMatrix (E := E) hY (h0 z hz) x (η x) (u z x (some none))
    (fun p => ((partialDeriv p η x : ℝ) : ℂ)) fun p => u z x (some (some p))
  simp only [RCLike.star_def, Complex.conj_ofReal, ← h6] at h7
  rw [h3, h4]
  exact h7.symm

end MolecularGround
