module

public import MolecularGround.Analysis.PolarParts

/-!
# A path that fits

If the closed operator `h` has a reduced inverse at every point of the segment between `b` and `b'`,
a path near this segment fits to it. One path serves finitely many operators and also the scalar
equation, whose solution is `s^{-z}` itself.
-/

open Filter Topology Metric
open scoped Nat Real

@[expose] public noncomputable section

namespace MolecularGround

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ξ χ : ι → E →L[ℂ] ℂ} {P R : E →L[ℂ] E}

/-- The bound for the inverse near a point where there is a reduced inverse. -/
theorem IsReducedInverse.norm_le {L L' : ℂ} (hR : IsReducedInverse ξ χ L P R) (hL : L' ≠ L)
    (h : 2 * (‖L' - L‖ * ‖R‖) ≤ 1) {u g : E} (hu : Solves ξ χ L' u g) :
    ‖u‖ ≤ (‖P‖ / ‖L' - L‖ + 2 * ‖R‖) * ‖g‖ := by
  have hu' : Solves ξ χ L u (g + (L' - L) • u) := hu.shift (by module)
  have h0 : 0 < ‖L' - L‖ := norm_pos_iff.2 (sub_ne_zero.2 hL)
  have h1 : ‖P u‖ ≤ ‖P‖ / ‖L' - L‖ * ‖g‖ := by
    have h2 := hR.eq_zero _ _ hu'
    rw [map_add, map_smul, add_eq_zero_iff_neg_eq] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm, ← norm_smul, ← h2, norm_neg]
    exact P.le_opNorm g
  have h2 : ‖u - P u‖ ≤ 2 * ‖R‖ * ‖g‖ := by
    have h3 : u - P u = R g + (L' - L) • R (u - P u) := by
      conv_lhs => rw [sub_eq_iff_eq_add'.2 (hR.eq_add _ _ hu')]
      rw [map_sub, hR.comp, sub_zero, map_add, map_smul]
    have h4 : ‖u - P u‖ ≤ ‖R‖ * ‖g‖ + ‖L' - L‖ * (‖R‖ * ‖u - P u‖) := by
      conv_lhs => rw [h3]
      refine (norm_add_le _ _).trans (add_le_add (R.le_opNorm _) ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (u - P u))]
  calc ‖u‖ = ‖P u + (u - P u)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- The inverse is bounded on a parallel of the segment. -/
theorem eventually_bound {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ L ∈ K, ∃ P R, IsReducedInverse ξ χ (L : ℂ) P R) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∃ C : ℝ, ∀ L ∈ K, ∀ u g, Solves ξ χ (L + μ * Complex.I) u g →
      ‖u‖ ≤ C * ‖g‖ := by
  refine hK.induction_on (p := fun K => ∀ᶠ μ : ℝ in 𝓝[>] 0, ∃ C : ℝ, ∀ L ∈ K, ∀ u g,
    Solves ξ χ (L + μ * Complex.I) u g → ‖u‖ ≤ C * ‖g‖) ?_ ?_ ?_ ?_
  · simp
  · exact fun s t hst ht => ht.mono fun μ ⟨C, hC⟩ => ⟨C, fun L hL => hC L (hst hL)⟩
  · intro s t hs ht
    filter_upwards [hs, ht] with μ ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C C', fun L hL u g hu => ?_⟩
    rcases hL with hL | hL
    · exact (hC L hL u g hu).trans (by gcongr; exact le_max_left _ _)
    · exact (hC' L hL u g hu).trans (by gcongr; exact le_max_right _ _)
  · intro L hL
    obtain ⟨P, R, hR⟩ := h L hL
    have hδ : 0 < 1 / (4 * (‖R‖ + 1)) := by positivity
    refine ⟨ball L (1 / (4 * (‖R‖ + 1))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with μ hμ
    refine ⟨‖P‖ / μ + 2 * ‖R‖, fun L' hL' u g hu => ?_⟩
    have h1 : ((L' : ℂ) + μ * Complex.I - L).im = μ := by simp
    have h2 : μ ≤ ‖(L' : ℂ) + μ * Complex.I - L‖ := by
      have := Complex.abs_im_le_norm ((L' : ℂ) + μ * Complex.I - L)
      rw [h1] at this
      exact (le_abs_self μ).trans this
    have h3 : ‖(L' : ℂ) + μ * Complex.I - L‖ ≤ 2 * (1 / (4 * (‖R‖ + 1))) := by
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs μ, abs_of_pos hμ.1]
      linarith [mem_ball_iff_norm.1 hL', hμ.2]
    refine (hR.norm_le (fun h0 => ?_) ?_ hu).trans ?_
    · rw [h0, sub_self, Complex.zero_im] at h1
      exact hμ.1.ne h1
    · calc _ ≤ 2 * (2 * (1 / (4 * (‖R‖ + 1))) * (‖R‖ + 1)) := by gcongr; linarith
        _ = 1 := by
          field_simp
          norm_num
    · have := hμ.1
      gcongr

/-- The series with one coefficient, which does not depend on `s`. -/
def constSeries (v : E) (k : ℤ) (a : ℕ) : E := if k = 0 ∧ a = 0 then v else 0

/-- The path is a parallel of the real axis between two vertical steps, and its steps are short
compared with the height. Then `s^{-z}` has the transform `β^{z-1} / Γ(z)`. -/
structure JumpPath.IsFlat (p : JumpPath) : Prop where
  im_point : ∀ i ≤ p.length, (p.point i).im = ‖p.start‖
  radius_le : 4 * p.radius ≤ ‖p.start‖
  im_endpoint : p.endpoint.im = 0
  start_le : 16 * ‖p.start‖ ≤ ‖p.endpoint‖

theorem hasTransform_powerKernel {p : JumpPath} (hp : p.IsFlat) :
    HasTransform p (constSeries (1 : ℂ)) (powerKernel p.endpoint 0) := by
  have hμ : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
  have hβ : p.endpoint ≠ 0 := norm_pos_iff.1 (by linarith [hp.start_le])
  have hpt : ∀ i ≤ p.length, ‖p.start‖ ≤ ‖p.point i‖ := fun i hi => by
    rw [← hp.im_point i hi]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  -- the scalar equation
  have hA : p.IsAdapted (fun _ : Unit => (0 : ℂ →L[ℂ] ℂ)) (fun _ => .id ℂ ℂ) 0 := by
    have h1 : ∀ L u g : ℂ, Solves (fun _ : Unit => (0 : ℂ →L[ℂ] ℂ)) (fun _ => .id ℂ ℂ) L u g →
        g + L * u = 0 := fun L u g h => (h ()).symm
    refine ⟨⟨.id ℂ ℂ, 0, ⟨fun u g h => ?_, fun u g h => ?_, fun u => rfl⟩, by simp⟩,
      fun i hi u g h => ?_, ⟨0, -(p.endpoint⁻¹ • .id ℂ ℂ), ⟨fun u g h => rfl, fun u g h => ?_,
        fun u => by simp⟩, ?_⟩⟩
    · simpa using h1 0 u g h
    · simp
    · have h2 := h1 _ u g h
      rw [zero_add, add_eq_zero_iff_eq_neg] at h2
      rw [h2, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_right (hp.radius_le.trans (hpt i hi)) (norm_nonneg _)
    · have h2 := h1 _ u g h
      rw [zero_add, add_eq_zero_iff_eq_neg] at h2
      simp [h2, hβ]
    · rw [norm_neg, norm_smul, norm_inv, ContinuousLinearMap.norm_id, mul_one, ← div_eq_mul_inv,
        div_le_one (norm_pos_iff.2 hβ)]
      exact hp.start_le
  obtain ⟨_, _, A, N, c, hS⟩ := HasTransform.zero (p := p) (E := ℂ)
  obtain ⟨H, h, B, A, N, c, hF⟩ := (hS.mono (le_max_left A 1) le_rfl le_rfl).exists_of_solves hA
    (F := constSeries 1) ⟨0, fun k hk a => by simp [constSeries, hk.ne']⟩
    (fun k a ha => by
      have : a ≠ 0 := by have := (le_max_right A 1).trans ha; omega
      simp [constSeries, this])
    fun k a _ => by
      have h1 : seriesDeriv 0 (constSeries (1 : ℂ)) k a = 0 := by
        by_cases hk : k + 2 = 0
        · obtain rfl : k = -2 := by omega
          simp [seriesDeriv, constSeries]
        · simp [seriesDeriv, constSeries, hk]
      simp [h1]
  -- the solution is the given function
  have h0 : ∀ i ≤ p.length, h i = powerKernel (p.point i) 0 := by
    intro i
    induction i with
    | zero =>
      refine fun _ => funext fun z => (hF.start z).unique ?_
      have hA0 : 0 < A := Nat.pos_of_ne_zero fun h0 => by
        have := hF.eq_zero_of_le 0 0 (by omega)
        simp [constSeries] at this
      have h1 := hasSum_single (f := fun k : ℤ => ∑ a ∈ Finset.range A,
        powerKernel p.start a (z - k / 2) • constSeries (1 : ℂ) k a) 0 fun k hk => by
          simp [constSeries, hk]
      convert h1 using 1
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hA0) fun a _ ha => by
        simp [constSeries, ha]]
      simp [constSeries, JumpPath.point]
    | succ i ih =>
      intro hi
      have hi' := Nat.le_of_succ_le hi
      refine funext fun z => (hF.step i hi z).unique ?_
      rw [ih hi', p.point_succ]
      refine hasSum_powerKernel (by rw [hp.im_point i hi']; exact hμ) ?_ ?_ z
      · linarith [hpt i hi', p.norm_step, hp.radius_le]
      · rw [← p.point_succ, hp.im_point _ hi]
        exact hμ.le
  have h1 : ∀ z : ℂ, c < z.re → HasSum (fun m : ℕ => (p.last ^ m / m !) • h p.length (z - m))
      (powerKernel p.endpoint 0 z) := fun z _ => by
    rw [h0 _ le_rfl]
    refine hasSum_powerKernel (by rw [hp.im_point _ le_rfl]; exact hμ) ?_ hp.im_endpoint.ge z
    have h2 : ‖p.endpoint‖ ≤ ‖p.point p.length‖ + ‖p.last‖ := norm_add_le _ _
    linarith [p.norm_last, hp.start_le]
  have hK := differentiable_powerKernel hβ 0
  have h2 : (fun z => Complex.sin (2 * π * z) ^ N • powerKernel p.endpoint 0 z) = B :=
    eq_of_eq_halfPlane (by fun_prop) hF.differentiable_num fun z hz => by
      rw [← hF.eq_num z (Or.inl hz), (hF.last z hz).unique (h1 z hz)]
  exact ⟨h, B, A, N, c, { hF with last := h1, eq_num := fun z _ => congrFun h2 z }⟩

theorem hasTransform_const {p : JumpPath} (hp : p.IsFlat) (v : E) :
    HasTransform p (constSeries v) fun z => powerKernel p.endpoint 0 z • v := by
  have h := (hasTransform_powerKernel hp).map (.toSpanSingleton ℂ v)
  convert h using 1
  · funext k a
    by_cases hka : k = 0 ∧ a = 0 <;> simp [constSeries, hka]
  · simp

/-- **A path that fits.** -/
theorem exists_jumpPath {κ : Type*} (s : Finset κ) {b b' : ℝ} (hb : b' ≠ b)
    (ξ χ : κ → ι → E →L[ℂ] ℂ)
    (h : ∀ n ∈ s, ∀ L ∈ Set.uIcc b b', ∃ P R, IsReducedInverse (ξ n) (χ n) (L : ℂ) P R) :
    ∃ p : JumpPath, p.endpoint = b' - b ∧ p.IsFlat ∧
      ∀ n ∈ s, p.IsAdapted (ξ n) (χ n) b := by
  have hβ : 0 < |b' - b| := abs_pos.2 (sub_ne_zero.2 hb)
  have h1 : ∀ T : E →L[ℂ] E, ∀ᶠ μ : ℝ in 𝓝[>] 0, 16 * μ * ‖T‖ ≤ 1 := fun T => by
    have h2 : Tendsto (fun μ : ℝ => 16 * μ * ‖T‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun μ : ℝ => 16 * μ * ‖T‖ := by fun_prop
      simpa using this.tendsto 0
    exact (h2.eventually_le_const one_pos).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ ∧ 16 * μ ≤ |b' - b| ∧ ∀ n ∈ s,
      (∃ P R, IsReducedInverse (ξ n) (χ n) (b : ℂ) P R ∧ 16 * μ * ‖R‖ ≤ 1) ∧
      (∃ P R, IsReducedInverse (ξ n) (χ n) (b' : ℂ) P R ∧ 16 * μ * ‖R‖ ≤ 1) ∧
      ∃ C : ℝ, ∀ L ∈ Set.uIcc b b', ∀ u g, Solves (ξ n) (χ n) (L + μ * Complex.I) u g →
        ‖u‖ ≤ C * ‖g‖ := by
    refine (eventually_mem_nhdsWithin).and (Eventually.and ?_ ((Finset.eventually_all s).2 ?_))
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < |b' - b| / 16 by positivity)] with μ hμ
      linarith [hμ.2]
    · intro n hn
      obtain ⟨P, R, hR⟩ := h n hn b Set.left_mem_uIcc
      obtain ⟨P', R', hR'⟩ := h n hn b' Set.right_mem_uIcc
      filter_upwards [h1 R, h1 R', eventually_bound isCompact_uIcc (h n hn)] with μ hμ hμ' hC
      exact ⟨⟨P, R, hR, hμ⟩, ⟨P', R', hR', hμ'⟩, hC⟩
  obtain ⟨μ, hμ, hμβ, hs⟩ := h2.exists
  have hC : ∃ C > 0, ∀ n ∈ s, ∀ L ∈ Set.uIcc b b', ∀ u g,
      Solves (ξ n) (χ n) (L + μ * Complex.I) u g → ‖u‖ ≤ C * ‖g‖ := by
    choose! C hC using fun n hn => (hs n hn).2.2
    refine ⟨∑ n ∈ s, |C n| + 1, by positivity, fun n hn L hL u g hu =>
      (hC n hn L hL u g hu).trans ?_⟩
    gcongr
    linarith [le_abs_self (C n), Finset.single_le_sum (f := fun n => |C n|)
      (fun _ _ => abs_nonneg _) hn]
  obtain ⟨C, hC0, hC⟩ := hC
  -- the path
  set r : ℝ := 1 / (4 * (C + 1 / μ)) with hr
  have hr0 : 0 < r := by positivity
  have hrC : 4 * r * C ≤ 1 := by
    rw [hr, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
    have : 0 < 1 / μ := by positivity
    linarith
  have hrμ : 4 * r ≤ μ := by
    rw [hr, mul_one_div, div_le_iff₀ (by positivity)]
    have : μ * (1 / μ) = 1 := mul_one_div_cancel hμ.ne'
    nlinarith
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * |b' - b| / r)
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  let p : JumpPath :=
    { start := μ * Complex.I
      step := ((b' - b) / M : ℝ)
      length := M
      last := -(μ * Complex.I)
      radius := r
      norm_last := norm_neg _
      start_ne := mul_ne_zero (Complex.ofReal_ne_zero.2 hμ.ne') Complex.I_ne_zero
      radius_pos := hr0
      norm_step := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hM0, mul_div_assoc',
          div_le_iff₀ hM0]
        rwa [div_le_iff₀ hr0, mul_comm (M : ℝ)] at hM }
  have hstart : ‖p.start‖ = μ := by simp [p, abs_of_pos hμ]
  have hpt : ∀ i, p.point i = (i * ((b' - b) / M) : ℝ) + μ * Complex.I := fun i => by
    simp only [JumpPath.point, p]
    push_cast
    ring
  have hend : p.endpoint = ((b' - b : ℝ) : ℂ) := by
    rw [JumpPath.endpoint, hpt, show (p.length : ℝ) = M from rfl, mul_div_cancel₀ _ hM0.ne']
    simp [p]
  refine ⟨p, by rw [hend]; push_cast; rfl, ⟨fun i _ => ?_, ?_, ?_, ?_⟩, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · rw [hpt, hstart]
    simp
  · rw [hstart]
    exact hrμ
  · rw [hend, Complex.ofReal_im]
  · rwa [hend, hstart, Complex.norm_real, Real.norm_eq_abs]
  · rw [hstart]
    exact (hs n hn).1
  · intro i hi u g hu
    have hi1 : (i : ℝ) / M ≤ 1 := by rw [div_le_one hM0]; exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i / M := by positivity
    have hL : b + i * ((b' - b) / M) ∈ Set.uIcc b b' := by
      rw [show b + i * ((b' - b) / M) = b + i / M * (b' - b) by ring, Set.mem_uIcc]
      rcases le_total b b' with hbb | hbb
      · exact Or.inl ⟨by nlinarith, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    have h3 := hC n hn _ hL u g (by
      convert hu using 1
      rw [hpt]
      push_cast
      ring)
    calc 4 * p.radius * ‖u‖ ≤ 4 * r * (C * ‖g‖) := by
          show 4 * r * ‖u‖ ≤ _
          gcongr
      _ = 4 * r * C * ‖g‖ := by ring
      _ ≤ 1 * ‖g‖ := by gcongr
      _ = ‖g‖ := one_mul _
  · rw [hstart, hend, ← Complex.ofReal_add, add_sub_cancel]
    exact (hs n hn).2.1

end MolecularGround
