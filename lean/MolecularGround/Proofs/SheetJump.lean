module

public import MolecularGround.Proofs.HalfStrip

/-!
# No jump across the positive axis

`Φ` is holomorphic off `[0, ∞)`. As a function of `w = log E` it continues through the positive
axis from above and from below, a little beyond the negative axis. If each continuation differs
from `Φ` there only by `exp (-c / √|E|)`, then `Φ` has no jump across the positive axis.
-/

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real

public section

namespace MolecularGround

/-- `A` continues `w ↦ Φ (exp w)` from the strip `0 < Im w < β` down to the line
`Im w = -(π + δ)`, for `Re w < x₀`. The function `exp w * A w` is bounded, and on this line `A` is
close to the value of `Φ` at the same point `exp w`, which has the argument `π - δ`. -/
structure IsSheet (Φ A : ℂ → ℂ) (δ β x₀ M c : ℝ) : Prop where
  differentiableOn : DifferentiableOn ℂ A {w | w.re < x₀ ∧ -(π + δ) < w.im ∧ w.im < β}
  continuousOn : ContinuousOn A {w | w.re < x₀ ∧ -(π + δ) ≤ w.im ∧ w.im < β}
  eq_exp : ∀ w : ℂ, w.re < x₀ → 0 < w.im → w.im < β → A w = Φ (exp w)
  norm_le : ∀ w : ℂ, w.re < x₀ → -(π + δ) ≤ w.im → w.im < β → ‖exp w * A w‖ ≤ M
  edge : ∀ w : ℂ, w.re < x₀ → w.im = -(π + δ) →
    ‖exp w * (A w - Φ (exp w))‖ ≤ M * Real.exp (-c * Real.exp (-w.re / 2))

/-- `Φ` continues from the upper half-plane across each point of the positive axis. -/
@[expose] def ContinuesAcross (Φ : ℂ → ℂ) : Prop :=
  ∀ E : ℝ, 0 < E → ∃ r > 0, ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball (E : ℂ) r) ∧
    ∀ z ∈ ball (E : ℂ) r, 0 < z.im → Ψ z = Φ z

/-! ### The sheets on a wide strip -/

lemma isOpen_compl_nonneg : IsOpen {z : ℂ | z.re < 0 ∨ z.im ≠ 0} :=
  (isOpen_lt continuous_re continuous_const).union (isOpen_ne_fun continuous_im continuous_const)

/-- `w ↦ Φ (exp w)` is holomorphic for `0 < Im w < 2 π` if `Φ` is holomorphic off `[0, ∞)`. -/
lemma differentiableAt_comp_exp {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {z | z.re < 0 ∨ z.im ≠ 0}) {w : ℂ} (h0 : 0 < w.im)
    (h1 : w.im < 2 * π) : DifferentiableAt ℂ (fun w => Φ (exp w)) w := by
  refine DifferentiableAt.comp w (hΦ.differentiableAt (isOpen_compl_nonneg.mem_nhds ?_))
    differentiableAt_exp
  have he := Real.exp_pos w.re
  by_cases h : w.im = π
  · left
    rw [exp_re, h, Real.cos_pi]
    linarith
  · right
    rw [exp_im]
    refine mul_ne_zero he.ne' fun h2 => h ?_
    have h3 : Real.sin (w.im - π) = 0 := by rw [Real.sin_sub_pi, h2, neg_zero]
    linarith [(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3]

namespace IsSheet

variable {Φ A : ℂ → ℂ} {δ β x₀ M c : ℝ}

/-- The sheet, continued to `|Im w| ≤ π + δ` by `Φ (exp w)`. -/
lemma exists_extension (h : IsSheet Φ A δ β x₀ M c) (hδ : 0 < δ) (hδ' : δ < π / 2)
    (hβ : π / 2 < β) (hΦ : DifferentiableOn ℂ Φ {z | z.re < 0 ∨ z.im ≠ 0}) {N : ℝ}
    (hN : ∀ z : ℂ, z.re < 0 → ‖z * Φ z‖ ≤ N) : ∃ a : ℂ → ℂ,
    DifferentiableOn ℂ a {w | w.re < x₀ ∧ |w.im| < π + δ} ∧
    ContinuousOn a {w | w.re < x₀ ∧ |w.im| ≤ π + δ} ∧
    (∀ w : ℂ, w.re < x₀ → |w.im| ≤ π + δ → ‖exp w * a w‖ ≤ max M N) ∧
    (∀ w : ℂ, w.re < x₀ → 0 < w.im → a w = Φ (exp w)) ∧ ∀ w : ℂ, w.im ≤ 0 → a w = A w := by
  have hπ := Real.pi_pos
  have hlt : IsOpen {w : ℂ | w.im < β} := isOpen_lt continuous_im continuous_const
  have hpos : IsOpen {w : ℂ | w.re < x₀ ∧ 0 < w.im} :=
    (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const continuous_im)
  let a : ℂ → ℂ := fun w => if w.im < β then A w else Φ (exp w)
  have h1 : ∀ w : ℂ, w.im < β → a w = A w := fun w hw => ite_eq_left hw
  have h2 : ∀ w : ℂ, w.re < x₀ → 0 < w.im → a w = Φ (exp w) := fun w hw hw' => by
    by_cases h3 : w.im < β
    · rw [h1 w h3, h.eq_exp w hw hw' h3]
    · exact ite_eq_right h3
  refine ⟨a, fun w hw => ?_, fun w hw => ?_, fun w hw hw' => ?_, h2, fun w hw => h1 w (by linarith)⟩
  · obtain ⟨hw1, hw2⟩ := hw
    rw [abs_lt] at hw2
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h3 : w.im < β
    · have hopen : IsOpen {w : ℂ | w.re < x₀ ∧ -(π + δ) < w.im ∧ w.im < β} :=
        (isOpen_lt continuous_re continuous_const).inter
          ((isOpen_lt continuous_const continuous_im).inter hlt)
      refine (h.differentiableOn.differentiableAt
        (hopen.mem_nhds ⟨hw1, hw2.1, h3⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hlt.mem_nhds h3] with v hv using h1 v hv
    · refine (differentiableAt_comp_exp hΦ (by linarith) (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [hpos.mem_nhds ⟨hw1, by linarith⟩] with v hv using h2 v hv.1 hv.2
  · obtain ⟨hw1, hw2⟩ := hw
    rw [abs_le] at hw2
    by_cases h3 : w.im < β
    · have h4 : ContinuousWithinAt A {w | w.re < x₀ ∧ |w.im| ≤ π + δ} w := by
        refine (h.continuousOn w ⟨hw1, hw2.1, h3⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hlt.mem_nhds h3)]
          with v hv hv' using ⟨hv.1, (abs_le.1 hv.2).1, hv'⟩
      refine h4.congr_of_eventuallyEq ?_ (h1 w h3)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hlt.mem_nhds h3)] with v hv using h1 v hv
    · refine ContinuousAt.continuousWithinAt ?_
      refine (differentiableAt_comp_exp hΦ (by linarith) (by linarith)).continuousAt.congr ?_
      filter_upwards [hpos.mem_nhds ⟨hw1, by linarith⟩] with v hv using (h2 v hv.1 hv.2).symm
  · rw [abs_le] at hw'
    by_cases h3 : w.im < β
    · rw [h1 w h3]
      exact (h.norm_le w hw hw'.1 h3).trans (le_max_left _ _)
    · rw [h2 w hw (by linarith)]
      refine (hN _ ?_).trans (le_max_right _ _)
      rw [exp_re]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))

/-- A weaker bound on a shorter strip. -/
lemma mono (h : IsSheet Φ A δ β x₀ M c) {x₁ M₁ c₁ : ℝ} (hx : x₁ ≤ x₀) (hM : M ≤ M₁)
    (hM₁ : 0 ≤ M₁) (hc : c₁ ≤ c) : IsSheet Φ A δ β x₁ M₁ c₁ where
  differentiableOn := h.differentiableOn.mono fun _ hw => ⟨hw.1.trans_le hx, hw.2⟩
  continuousOn := h.continuousOn.mono fun _ hw => ⟨hw.1.trans_le hx, hw.2⟩
  eq_exp w hw := h.eq_exp w (hw.trans_le hx)
  norm_le w hw h1 h2 := (h.norm_le w (hw.trans_le hx) h1 h2).trans hM
  edge w hw h1 := by
    refine (h.edge w (hw.trans_le hx) h1).trans
      ((mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM₁))
    nlinarith [Real.exp_pos (-w.re / 2)]

end IsSheet

/-- The two sheets agree on the real axis, if they are close on their lower edges. -/
theorem eq_conj_of_sheets {Φ A₁ A₂ : ℂ → ℂ} {δ M β₁ x₁ M₁ c₁ β₂ x₂ M₂ c₂ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < π / 2) (hβ₁ : π / 2 < β₁) (hβ₂ : π / 2 < β₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hΦ : DifferentiableOn ℂ Φ {z | z.re < 0 ∨ z.im ≠ 0})
    (hM : ∀ z : ℂ, z.re < 0 → ‖z * Φ z‖ ≤ M) (h₁ : IsSheet Φ A₁ δ β₁ x₁ M₁ c₁)
    (h₂ : IsSheet (fun z => conj (Φ (conj z))) A₂ δ β₂ x₂ M₂ c₂) {x : ℝ} (hx₁ : x < x₁)
    (hx₂ : x < x₂) : A₁ x = conj (A₂ x) := by
  have hπ := Real.pi_pos
  have hΦ' : DifferentiableOn ℂ (fun z => conj (Φ (conj z))) {z | z.re < 0 ∨ z.im ≠ 0} := by
    intro z hz
    have h3 : DifferentiableAt ℂ Φ (conj z) :=
      hΦ.differentiableAt (isOpen_compl_nonneg.mem_nhds (by simpa using hz))
    have h4 := h3.conj_conj
    rw [conj_conj] at h4
    exact h4.differentiableWithinAt
  have hM' : ∀ z : ℂ, z.re < 0 → ‖z * conj (Φ (conj z))‖ ≤ M := fun z hz => by
    simpa using hM (conj z) (by simpa using hz)
  obtain ⟨a, ha, hac, haM, haΦ, haA⟩ := h₁.exists_extension hδ hδ' hβ₁ hΦ hM
  obtain ⟨b, hb, hbc, hbM, hbΦ, hbA⟩ := h₂.exists_extension hδ hδ' hβ₂ hΦ' hM'
  -- the difference of the two sheets, on the strip `|Im z| ≤ (π + δ) / 2`
  let d : ℂ → ℂ := fun w => exp w * (a w - conj (b (conj w)))
  have hd (w : ℂ) : ‖d w‖ ≤ ‖exp w * a w‖ + ‖exp (conj w) * b (conj w)‖ := by
    have h3 : d w = exp w * a w - conj (exp (conj w) * b (conj w)) := by
      simp only [d, map_mul, ← exp_conj, conj_conj, mul_sub]
    rw [h3]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_conj])
  let X : ℝ := min x₁ x₂
  let N : ℝ := max (max M₁ M + max M₂ M) (max |M₁| |M₂|)
  have hN : 0 ≤ N := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₁' := h₁.mono (x₁ := X) (M₁ := N) (c₁ := min c₁ c₂) (min_le_left _ _)
    ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))) hN (min_le_left _ _)
  have h₂' := h₂.mono (x₁ := X) (M₁ := N) (c₁ := min c₁ c₂) (min_le_right _ _)
    ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN (min_le_right _ _)
  have hX (z : ℂ) (hz : z.re < X / 2) : (2 * z).re < x₁ ∧ (2 * z).re < x₂ := by
    have h3 : (2 * z).re = 2 * z.re := by simp
    rw [h3, ← lt_min_iff]
    change 2 * z.re < X
    linarith
  have him (z : ℂ) : (2 * z).im = 2 * z.im := by simp
  have hopen (x : ℝ) : IsOpen {w : ℂ | w.re < x ∧ |w.im| < π + δ} :=
    (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im.abs continuous_const)
  have key := eq_zero_of_decay_on_edges (d := fun z => d (2 * z)) (θ := (π + δ) / 2) (x₀ := X / 2)
    (M := N) (c := min c₁ c₂) (by linarith) (lt_min hc₁ hc₂) ?_ ?_ ?_ ?_ (z := (x / 2 : ℝ))
    (by rw [ofReal_re]; linarith [lt_min hx₁ hx₂]) (by simp; positivity)
  · have h3 : (2 : ℂ) * ((x / 2 : ℝ) : ℂ) = x := by push_cast; ring
    simp only [h3, d, conj_ofReal, mul_eq_zero, exp_ne_zero, false_or, sub_eq_zero] at key
    rwa [haA x (by simp), hbA x (by simp)] at key
  · -- holomorphic
    intro z hz
    have h3 : |(2 * z).im| < π + δ := by
      rw [him, abs_mul, abs_two]
      linarith [hz.2]
    have h4 : DifferentiableAt ℂ a (2 * z) :=
      ha.differentiableAt ((hopen x₁).mem_nhds ⟨(hX z hz.1).1, h3⟩)
    have h5 : DifferentiableAt ℂ b (conj (2 * z)) :=
      hb.differentiableAt ((hopen x₂).mem_nhds ⟨by simpa using (hX z hz.1).2, by simpa using h3⟩)
    have h6 := h5.conj_conj
    rw [conj_conj] at h6
    exact ((differentiableAt_exp.fun_mul (h4.fun_sub h6)).comp z
      (differentiableAt_id.const_mul 2)).differentiableWithinAt
  · -- continuous up to the edges
    have h3 : MapsTo (fun z : ℂ => 2 * z) {z | z.re < X / 2 ∧ |z.im| ≤ (π + δ) / 2}
        {w | w.re < x₁ ∧ |w.im| ≤ π + δ} := fun z hz => ⟨(hX z hz.1).1, by
      rw [him, abs_mul, abs_two]
      linarith [hz.2]⟩
    have h4 : MapsTo (fun z : ℂ => conj (2 * z)) {z | z.re < X / 2 ∧ |z.im| ≤ (π + δ) / 2}
        {w | w.re < x₂ ∧ |w.im| ≤ π + δ} := fun z hz => ⟨by simpa using (hX z hz.1).2, by
      rw [conj_im, abs_neg, him, abs_mul, abs_two]
      linarith [hz.2]⟩
    have h5 : Continuous fun z : ℂ => 2 * z := by fun_prop
    exact (continuous_exp.comp h5).continuousOn.mul ((hac.comp h5.continuousOn h3).sub
      (continuous_conj.comp_continuousOn (hbc.comp (continuous_conj.comp h5).continuousOn h4)))
  · -- bounded
    intro z hz hz'
    have h3 : |(2 * z).im| ≤ π + δ := by
      rw [him, abs_mul, abs_two]
      linarith
    refine (hd _).trans (le_trans ?_ (le_max_left _ _))
    exact add_le_add (haM _ (hX z hz).1 h3) (hbM _ (by simpa using (hX z hz).2) (by simpa using h3))
  · -- small on the edges
    intro z hz hz'
    have h3 : -(2 * z).re / 2 = -z.re := by simp; ring
    have h4 : |(2 * z).im| = π + δ := by
      rw [him, abs_mul, abs_two, hz']
      ring
    have hzX : (2 * z).re < X := lt_min (hX z hz).1 (hX z hz).2
    rcases (abs_eq (by linarith)).1 h4 with h5 | h5
    · have h6 : (conj (2 * z)).im = -(π + δ) := by rw [conj_im, h5]
      have h7 := h₂'.edge (conj (2 * z)) (by simpa using hzX) h6
      rw [conj_re, h3] at h7
      refine le_trans (le_of_eq ?_) h7
      simp only [d]
      rw [haΦ _ (hX z hz).1 (by linarith), hbA _ (by linarith), ← norm_conj, ← norm_neg]
      simp only [map_mul, map_sub, ← exp_conj, conj_conj]
      congr 1
      ring
    · have h7 := h₁'.edge (2 * z) hzX h5
      rw [h3] at h7
      refine le_trans (le_of_eq ?_) h7
      simp only [d]
      rw [haA _ (by linarith), hbΦ _ (by simpa using (hX z hz).2) (by rw [conj_im]; linarith),
        ← exp_conj, conj_conj, conj_conj]

/-! ### The jump -/

lemma tendsto_ofReal_add_mul_I (y : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * I) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 y) := by
  have h1 : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * I := by fun_prop
  have h2 := h1.tendsto (0, y)
  simp only [ofReal_zero, zero_mul, add_zero, nhds_prod_eq] at h2
  exact h2.mono_left (prod_mono_left _ nhdsWithin_le_nhds)

/-- Near a point of the positive axis the jump of `Φ` has a limit. It is the restriction of a
holomorphic function to the real axis. -/
lemma exists_tendsto_jump {Φ : ℂ → ℂ} (h₁ : ContinuesAcross Φ)
    (h₂ : ContinuesAcross fun z => conj (Φ (conj z))) {E : ℝ} (hE : 0 < E) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F E ∧ ∀ᶠ y : ℝ in 𝓝 E,
      Tendsto (fun p : ℝ × ℝ => Φ (p.2 + p.1 * I) - Φ (p.2 - p.1 * I)) (𝓝[>] 0 ×ˢ 𝓝 y)
        (𝓝 (F y)) := by
  obtain ⟨r, hr, Ψ, hΨ, hΨΦ⟩ := h₁ E hE
  obtain ⟨s, hs, Ψ', hΨ', hΨΦ'⟩ := h₂ E hE
  have h3 : ∀ z ∈ ball (E : ℂ) r, DifferentiableAt ℂ Ψ z := fun z hz =>
    hΨ.differentiableAt (isOpen_ball.mem_nhds hz)
  have h4 : ∀ z ∈ ball (E : ℂ) s, DifferentiableAt ℂ Ψ' z := fun z hz =>
    hΨ'.differentiableAt (isOpen_ball.mem_nhds hz)
  have hconj : ∀ z ∈ ball (E : ℂ) s, conj z ∈ ball (E : ℂ) s := fun z hz => by
    rw [mem_ball, ← conj_ofReal, dist_conj_conj]
    exact hz
  refine ⟨fun z => Ψ z - conj (Ψ' (conj z)), ?_, ?_⟩
  · refine DifferentiableOn.analyticAt (s := ball (E : ℂ) (min r s)) (fun z hz => ?_)
      (ball_mem_nhds _ (lt_min hr hs))
    have h5 := (h4 _ (hconj z (ball_subset_ball (min_le_right _ _) hz))).conj_conj
    rw [conj_conj] at h5
    exact ((h3 z (ball_subset_ball (min_le_left _ _) hz)).fun_sub h5).differentiableWithinAt
  · have hball : ∀ᶠ y : ℝ in 𝓝 E, (y : ℂ) ∈ ball (E : ℂ) (min r s) :=
      continuous_ofReal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (lt_min hr hs))
    filter_upwards [hball] with y hy
    have h5 := tendsto_ofReal_add_mul_I y
    have h6 := ((h3 y (ball_subset_ball (min_le_left _ _) hy)).continuousAt.tendsto.comp h5).sub
      ((continuous_conj.tendsto _).comp
        ((h4 y (ball_subset_ball (min_le_right _ _) hy)).continuousAt.tendsto.comp h5))
    simp only [conj_ofReal]
    refine h6.congr' ?_
    filter_upwards [h5 (isOpen_ball.mem_nhds hy),
      tendsto_fst (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with p hp hp'
    have h7 : 0 < ((p.2 : ℂ) + p.1 * I).im := by simpa using hp'
    simp only [Function.comp_apply]
    rw [hΨΦ _ (ball_subset_ball (min_le_left _ _) hp) h7,
      hΨΦ' _ (ball_subset_ball (min_le_right _ _) hp) h7, conj_conj]
    congr 2
    simp [sub_eq_add_neg]

/-- A limit of `Φ` from the upper half-plane, given by a sheet. -/
lemma IsSheet.tendsto {Φ A : ℂ → ℂ} {δ β x₀ M c : ℝ} (h : IsSheet Φ A δ β x₀ M c) (hδ : 0 < δ)
    (hβ : 0 < β) {y : ℝ} (hy : 0 < y) (hyx : Real.log y < x₀) :
    Tendsto (fun p : ℝ × ℝ => Φ (p.2 + p.1 * I)) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (A (Real.log y))) := by
  have h6 : Tendsto (fun p : ℝ × ℝ => log ((p.2 : ℂ) + p.1 * I)) (𝓝[>] 0 ×ˢ 𝓝 y)
      (𝓝 (Real.log y : ℂ)) := by
    rw [ofReal_log hy.le]
    exact (continuousAt_clog (ofReal_mem_slitPlane.2 hy)).tendsto.comp (tendsto_ofReal_add_mul_I y)
  have hopen : {w : ℂ | w.re < x₀ ∧ -(π + δ) < w.im ∧ w.im < β} ∈ 𝓝 (Real.log y : ℂ) :=
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const
      continuous_im).inter (isOpen_lt continuous_im continuous_const))).mem_nhds
      ⟨by simpa using hyx, by simpa using by linarith [Real.pi_pos], by simpa using hβ⟩
  refine ((h.differentiableOn.differentiableAt hopen).continuousAt.tendsto.comp h6).congr' ?_
  filter_upwards [h6 hopen, tendsto_fst (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with p hp hp'
  have h7 : 0 < ((p.2 : ℂ) + p.1 * I).im := by simpa using hp'
  have h8 : (p.2 : ℂ) + p.1 * I ≠ 0 := fun h9 => by simp [h9] at h7
  simp only [Function.comp_apply]
  rw [h.eq_exp _ hp.1 ?_ hp.2.2, exp_log h8]
  rw [log_im]
  exact (arg_nonneg_iff.2 h7.le).lt_of_ne fun h9 => h7.ne' (arg_eq_zero_iff.1 h9.symm).2

/-- **No jump.** The two sheets of `Φ` and of `z ↦ conj (Φ (conj z))` are close on their lower
edges. Then `Φ` has no jump across the positive axis. -/
theorem tendsto_jump_of_sheets {Φ A₁ A₂ : ℂ → ℂ} {δ M β₁ x₁ M₁ c₁ β₂ x₂ M₂ c₂ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < π / 2) (hβ₁ : π / 2 < β₁) (hβ₂ : π / 2 < β₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hΦ : DifferentiableOn ℂ Φ {z | z.re < 0 ∨ z.im ≠ 0})
    (hM : ∀ z : ℂ, z.re < 0 → ‖z * Φ z‖ ≤ M) (h₁ : IsSheet Φ A₁ δ β₁ x₁ M₁ c₁)
    (h₂ : IsSheet (fun z => conj (Φ (conj z))) A₂ δ β₂ x₂ M₂ c₂) (hΨ₁ : ContinuesAcross Φ)
    (hΨ₂ : ContinuesAcross fun z => conj (Φ (conj z))) :
    TendstoLocallyUniformlyOn
      (fun (ε x : ℝ) => Φ (x + ε * I) - Φ (x - ε * I)) 0 (𝓝[>] 0) (Ioi 0) := by
  have hπ := Real.pi_pos
  let J : ℝ → ℂ := fun y =>
    limUnder (𝓝[>] 0 ×ˢ 𝓝 y) fun p : ℝ × ℝ => Φ (p.2 + p.1 * I) - Φ (p.2 - p.1 * I)
  have hJ : AnalyticOnNhd ℝ J (Ioi 0) := fun E hE => by
    obtain ⟨F, hF, hFJ⟩ := exists_tendsto_jump hΨ₁ hΨ₂ hE
    refine AnalyticAt.congr (f := fun y : ℝ => F y) ?_ ?_
    · exact (hF.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt E)
    · filter_upwards [hFJ] with y hy using hy.limUnder_eq.symm
  -- the jump is zero near `0`
  let X : ℝ := min x₁ x₂
  have h0 : ∀ y : ℝ, 0 < y → y < Real.exp X → J y = 0 := fun y hy hyX => by
    have h3 : Real.log y < X := (Real.log_lt_iff_lt_exp hy).2 hyX
    have h4 := h₁.tendsto hδ (by linarith) hy (h3.trans_le (min_le_left _ _))
    have h5 := (continuous_conj.tendsto _).comp
      (h₂.tendsto hδ (by linarith) hy (h3.trans_le (min_le_right _ _)))
    have h6 := h4.sub h5
    rw [eq_conj_of_sheets hδ hδ' hβ₁ hβ₂ hc₁ hc₂ hΦ hM h₁ h₂ (h3.trans_le (min_le_left _ _))
      (h3.trans_le (min_le_right _ _)), sub_self] at h6
    refine Tendsto.limUnder_eq (h6.congr fun p => ?_)
    simp [sub_eq_add_neg]
  have hX := Real.exp_pos X
  have hJ0 : EqOn J 0 (Ioi 0) := hJ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioi (z₀ := Real.exp X / 2) (by simpa using hX) (by
      filter_upwards [Ioo_mem_nhds (half_pos hX) (half_lt_self hX)] with y hy using h0 y hy.1 hy.2)
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro E hE
  obtain ⟨F, -, hF⟩ := exists_tendsto_jump hΨ₁ hΨ₂ hE
  have h3 := hF.self_of_nhds
  rw [← h3.limUnder_eq] at h3
  change Tendsto _ _ (𝓝 (J E)) at h3
  rw [hJ0 hE, Pi.zero_apply] at h3
  exact (tendsto_comap_iff.1 (nhds_eq_comap_uniformity (x := (0 : ℂ)) ▸ h3)).mono_left
    (prod_mono_right _ nhdsWithin_le_nhds)

end MolecularGround
