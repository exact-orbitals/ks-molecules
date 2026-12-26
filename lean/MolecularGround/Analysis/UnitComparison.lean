module

public import MolecularGround.Analysis.UnitSolution
public import MolecularGround.Analysis.DifferenceQuotients

/-!
# The comparison of two solutions of the equation of the unit vectors

Let `u` and `u'` be unit vectors that solve the equation with the densities `ρ` and `ρ'`. Since
`⟨u' - u, u'⟩ = ½ |u' - u|² = -⟨u' - u, u⟩`, the difference of the two equations, tested with
`η² (u' - u)`, contains the squares of the gradients only in the term
`½ (ρ |∇u|² + ρ' |∇u'|²) |η (u' - u)|²` (`unitDensity_sub`). Let the integrals of `ρ |∇u|² |f|²` and
`ρ' |∇u'|² |f|²` be at most `θ < 1` times the kinetic energy of `f`, up to a multiple of `|f|²`.
Then the gradient of `η (u' - u)` is bounded in `L²` by `u' - u` and `ρ' - ρ`
(`IsUnitSolution.exists_integral_le`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The density of the equation of the unit vectors at one point, tested with `z`. -/
def unitDensity (D : H →L[ℝ] H) (ρ : ℝ) (u : H) (du : Fin 3 → H) (z : H) (dz : Fin 3 → H) : ℝ :=
  ρ * (∑ a, ⟪dz a, du a⟫_ℝ - (∑ a, ‖du a‖ ^ 2 - 2 * ⟪D u, u⟫_ℝ) * ⟪z, u⟫_ℝ - 2 * ⟪z, D u⟫_ℝ)

/-- The difference of the densities of two unit vectors, tested with the difference. -/
lemma unitDensity_sub (D : H →L[ℝ] H) {ρ ρ' e : ℝ} {u u' : H} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (du du' : Fin 3 → H) (de : Fin 3 → ℝ) :
    unitDensity D ρ' u' du' (e • e • (u' - u)) (fun a =>
        e • (e • (du' a - du a) + de a • (u' - u)) + de a • e • (u' - u)) -
      unitDensity D ρ u du (e • e • (u' - u)) (fun a =>
        e • (e • (du' a - du a) + de a • (u' - u)) + de a • e • (u' - u)) =
      ρ * ∑ a, (‖e • (du' a - du a) + de a • (u' - u)‖ ^ 2 - de a ^ 2 * ‖u' - u‖ ^ 2) +
        (ρ' - ρ) * ∑ a, ⟪e • (e • (du' a - du a) + de a • (u' - u)) + de a • e • (u' - u),
          du' a⟫_ℝ -
        1 / 2 * (ρ' * ∑ a, ‖du' a‖ ^ 2 + ρ * ∑ a, ‖du a‖ ^ 2) * ‖e • (u' - u)‖ ^ 2 +
        (ρ' * ⟪D u', u'⟫_ℝ + ρ * ⟪D u, u⟫_ℝ) * ‖e • (u' - u)‖ ^ 2 -
        2 * ρ * ⟪e • e • (u' - u), D (u' - u)⟫_ℝ -
        2 * (ρ' - ρ) * ⟪e • e • (u' - u), D u'⟫_ℝ := by
  have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h2 : ⟪u', u'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu', one_pow]
  simp only [unitDensity, Fin.sum_univ_three, ← real_inner_self_eq_norm_sq, map_sub, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, real_inner_comm u u', real_inner_comm (du _) (du' _), real_inner_comm u (du _),
    real_inner_comm u' (du _), real_inner_comm u (du' _), real_inner_comm u' (du' _)]
  ring

/-- The constant in the comparison of two unit vectors. -/
noncomputable def unitConstant (m M A K ε : ℝ) : ℝ :=
  3 * M * A ^ 2 + 3 * A ^ 2 + 5 * M * K + K ^ 2 + 1 + 1 / (4 * ε * m)

/-- **The comparison of two unit vectors at one point.** -/
lemma mul_sum_sq_le_unitDensity_sub (D : H →L[ℝ] H) {ρ ρ' e m M A κ ε : ℝ} {u u' : H}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (du du' : Fin 3 → H) {de : Fin 3 → ℝ} (hm : 0 < m) (hε : 0 < ε)
    (h1 : m ≤ ρ) (h2 : ρ ≤ M) (h3 : |ρ' - ρ| ≤ κ) (h4 : κ ≤ m) (he : |e| ≤ 1)
    (hde : ∀ a, |de a| ≤ A) :
    ρ * ∑ a, ‖e • (du' a - du a) + de a • (u' - u)‖ ^ 2 ≤
      unitDensity D ρ' u' du' (e • e • (u' - u)) (fun a =>
        e • (e • (du' a - du a) + de a • (u' - u)) + de a • e • (u' - u)) -
      unitDensity D ρ u du (e • e • (u' - u)) (fun a =>
        e • (e • (du' a - du a) + de a • (u' - u)) + de a • e • (u' - u)) +
      1 / 2 * (ρ' * ∑ a, ‖du' a‖ ^ 2 + ρ * ∑ a, ‖du a‖ ^ 2) * ‖e • (u' - u)‖ ^ 2 +
      ε * (ρ * ∑ a, ‖e • (du' a - du a) + de a • (u' - u)‖ ^ 2) +
      unitConstant m M A ‖D‖ ε * (‖u' - u‖ ^ 2 + κ ^ 2 * (1 + ∑ a, ‖du' a‖ ^ 2)) := by
  rw [unitDensity_sub D hu hu']
  have hA : 0 ≤ A := (abs_nonneg _).trans (hde 0)
  have hκ : 0 ≤ κ := (abs_nonneg _).trans h3
  have hρ : 0 < ρ := hm.trans_le h1
  have hK : 0 ≤ ‖D‖ := norm_nonneg D
  set K := ‖D‖
  set h := u' - u
  set N := ‖h‖
  have hN : 0 ≤ N := norm_nonneg h
  have hf : ‖e • h‖ ≤ N := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left hN he
  have hz : ‖e • e • h‖ ≤ N := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hf
  have hf2 : ‖e • h‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
  have hρ' : |ρ'| ≤ 2 * M := by
    have := abs_le.1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hDu : ∀ w : H, ‖w‖ = 1 → |⟪D w, w⟫_ℝ| ≤ K := fun w hw =>
    (abs_real_inner_le_norm _ _).trans (by simpa [hw] using D.le_opNorm w)
  -- the terms of the second line
  have t1 : ∀ a, |⟪e • (e • (du' a - du a) + de a • h) + de a • e • h, du' a⟫_ℝ| * κ ≤
      ε * (ρ * ‖e • (du' a - du a) + de a • h‖ ^ 2) + A ^ 2 * N ^ 2 +
        (1 + 1 / (4 * ε * m)) * (κ ^ 2 * ‖du' a‖ ^ 2) := fun a => by
    set p := ‖e • (du' a - du a) + de a • h‖
    set q := ‖du' a‖
    have hp : 0 ≤ p := norm_nonneg _
    have hq : 0 ≤ q := norm_nonneg _
    have h5 : ‖e • (e • (du' a - du a) + de a • h) + de a • e • h‖ ≤ p + A * N := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left hp he
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hde a) hf (norm_nonneg _) hA
    have h6 : |⟪e • (e • (du' a - du a) + de a • h) + de a • e • h, du' a⟫_ℝ| ≤ (p + A * N) * q :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h5 hq)
    have h7 : p * q * κ ≤ ε * (m * p ^ 2) + 1 / (4 * ε * m) * (κ ^ 2 * q ^ 2) := by
      have h8 : ε * (m * p ^ 2) + 1 / (4 * ε * m) * (κ ^ 2 * q ^ 2) - p * q * κ =
          (2 * ε * m * p - κ * q) ^ 2 / (4 * ε * m) := by
        field_simp
        ring
      have h9 : 0 ≤ (2 * ε * m * p - κ * q) ^ 2 / (4 * ε * m) := by positivity
      linarith
    have h8 : ε * (m * p ^ 2) ≤ ε * (ρ * p ^ 2) := by gcongr
    have h9 : A * N * q * κ ≤ A ^ 2 * N ^ 2 + κ ^ 2 * q ^ 2 := by
      nlinarith [sq_nonneg (A * N - q * κ), mul_nonneg (mul_nonneg hA hN) (mul_nonneg hq hκ)]
    have h10 := mul_le_mul_of_nonneg_right h6 hκ
    linarith
  have hsq : ∀ a, de a ^ 2 ≤ A ^ 2 := fun a => sq_le_sq' (abs_le.1 (hde a)).1 (abs_le.1 (hde a)).2
  have b1 : ρ * ∑ a, (‖e • (du' a - du a) + de a • h‖ ^ 2 - de a ^ 2 * N ^ 2) ≥
      ρ * ∑ a, ‖e • (du' a - du a) + de a • h‖ ^ 2 - 3 * M * A ^ 2 * N ^ 2 := by
    rw [Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul]
    have h5 : ∑ a, de a ^ 2 ≤ 3 * A ^ 2 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun a => de a ^ 2) (A ^ 2) fun a _ => hsq a
    have h6 : ρ * ((∑ a, de a ^ 2) * N ^ 2) ≤ M * (3 * A ^ 2 * N ^ 2) :=
      mul_le_mul h2 (mul_le_mul_of_nonneg_right h5 (sq_nonneg N)) (mul_nonneg
        (Finset.sum_nonneg fun a _ => sq_nonneg _) (sq_nonneg _)) (hρ.le.trans h2)
    linarith
  have b2 : (ρ' - ρ) * ∑ a, ⟪e • (e • (du' a - du a) + de a • h) + de a • e • h, du' a⟫_ℝ ≥
      -(ε * (ρ * ∑ a, ‖e • (du' a - du a) + de a • h‖ ^ 2) + 3 * (A ^ 2 * N ^ 2) +
        (1 + 1 / (4 * ε * m)) * (κ ^ 2 * ∑ a, ‖du' a‖ ^ 2)) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul]
    refine (mul_le_mul h3 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hκ).trans ?_
    rw [mul_comm, Finset.sum_mul]
    refine (Finset.sum_le_sum fun a _ => t1 a).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have b3 : (ρ' * ⟪D u', u'⟫_ℝ + ρ * ⟪D u, u⟫_ℝ) * ‖e • h‖ ^ 2 ≥ -(3 * M * K * N ^ 2) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖e • h‖)]
    refine mul_le_mul ?_ hf2 (sq_nonneg _) (by have := hρ.le.trans h2; positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hρ]
    have h5 := mul_le_mul hρ' (hDu u' hu') (abs_nonneg _) (by linarith)
    have h6 := mul_le_mul h2 (hDu u hu) (abs_nonneg _) (by linarith)
    linarith
  have b4 : 2 * ρ * ⟪e • e • h, D h⟫_ℝ ≤ 2 * M * K * N ^ 2 := by
    have h5 : ⟪e • e • h, D h⟫_ℝ ≤ N * (K * N) := (real_inner_le_norm _ _).trans
      (mul_le_mul hz (D.le_opNorm h) (norm_nonneg _) hN)
    have h6 : 0 ≤ N * (K * N) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 hρ.le, mul_le_mul_of_nonneg_right h2 h6]
  have b5 : 2 * (ρ' - ρ) * ⟪e • e • h, D u'⟫_ℝ ≤ K ^ 2 * N ^ 2 + κ ^ 2 := by
    have h5 : |⟪e • e • h, D u'⟫_ℝ| ≤ N * K := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hz (by simpa [hu'] using D.le_opNorm u') (norm_nonneg _) hN)
    have h6 : (ρ' - ρ) * ⟪e • e • h, D u'⟫_ℝ ≤ κ * (N * K) := (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul h3 h5 (abs_nonneg _) hκ))
    nlinarith [sq_nonneg (K * N - κ)]
  have h0 : 0 ≤ 1 / (4 * ε * m) := by positivity
  have hW : 0 ≤ κ ^ 2 * ∑ a, ‖du' a‖ ^ 2 := by positivity
  have hM : 0 ≤ M := hρ.le.trans h2
  have b6 : 0 ≤ (3 * M * A ^ 2 + 3 * A ^ 2 + 5 * M * K + K ^ 2) *
      (κ ^ 2 * (1 + ∑ a, ‖du' a‖ ^ 2)) := by positivity
  have b7 : 0 ≤ (1 + 1 / (4 * ε * m)) * N ^ 2 + 1 / (4 * ε * m) * κ ^ 2 := by positivity
  unfold unitConstant
  linarith

variable [CompleteSpace H] {ρ : R3 → ℝ} {D : H →L[ℝ] H} {u : R3 → H} {du : Fin 3 → R3 → H}

/-- The density of the equation is locally integrable. -/
lemma IsUnitSolution.locallyMemLp_unitDensity (h : IsUnitSolution ρ D u du) (hρ : Continuous ρ)
    {z : R3 → H} {dz : Fin 3 → R3 → H} (hz : IsLocalH1 Set.univ z dz) :
    LocallyMemLp Set.univ (fun x => unitDensity D (ρ x) (u x) (fun a => du a x) (z x)
      fun a => dz a x) 1 := by
  have h1 := h.isLocalH1
  have h2 : LocallyMemLp Set.univ (fun x => ∑ a, ⟪dz a x, du a x⟫_ℝ) 1 :=
    .sum fun a _ => (hz.gradient a).inner (h1.gradient a)
  have h3 : LocallyMemLp Set.univ (fun x => ∑ a, ‖du a x‖ ^ 2) 1 :=
    .sum fun a _ => (h1.gradient a).sq_norm
  have h4 : LocallyMemLp Set.univ (fun x => ⟪D (u x), u x⟫_ℝ) ∞ :=
    (h1.clm D).bounded.inner h1.bounded
  have h5 : LocallyMemLp Set.univ (fun x => ⟪z x, u x⟫_ℝ) ∞ := hz.bounded.inner h1.bounded
  have h6 : LocallyMemLp Set.univ (fun x => ⟪z x, D (u x)⟫_ℝ) ∞ :=
    hz.bounded.inner (h1.clm D).bounded
  exact (LocallyMemLp.of_continuousOn (p := ∞) hρ.continuousOn).mul
    ((h2.sub ((h3.sub ((h4.const_mul 2).mono_exponent le_top)).mul h5)).sub
      ((h6.const_mul 2).mono_exponent le_top))

/-- The strict inequality for `|∇u|²`, with the constants `θ` and `B`, for functions with support
in `S`. -/
def HasGap (ρ : R3 → ℝ) (du : Fin 3 → R3 → H) (S : Set R3) (θ B : ℝ) : Prop :=
  ∀ (f : R3 → H) df, IsLocalH1 Set.univ f df → HasCompactSupport f → tsupport f ⊆ S →
    ∫ x, ρ x * ((∑ a, ‖du a x‖ ^ 2) * ‖f x‖ ^ 2) ≤
      θ * (∫ x, ρ x * ∑ a, ‖df a x‖ ^ 2) + B * ∫ x, ρ x * ‖f x‖ ^ 2

/-- **The comparison of two solutions.** -/
theorem IsUnitSolution.exists_integral_le (h : IsUnitSolution ρ D u du) (hρ : Continuous ρ)
    (h0 : ∀ x, 0 < ρ x) {η : R3 → ℝ} (hη : IsTest η) (hη1 : ∀ x, η x ∈ Set.Icc 0 1) {θ B : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hB : 0 ≤ B) (hg : HasGap ρ du (tsupport η) θ B) :
    ∃ C δ, 0 < δ ∧ ∀ ρ' u' du' κ, IsUnitSolution ρ' D u' du' → Continuous ρ' → κ ≤ δ →
      (∀ x ∈ tsupport η, |ρ' x - ρ x| ≤ κ) → HasGap ρ' du' (tsupport η) θ B →
      ∀ a, ∫ x, ‖η x • (du' a x - du a x) + partialDeriv a η x • (u' x - u x)‖ ^ 2 ≤
        C * ((∫ x in tsupport η, ‖u' x - u x‖ ^ 2) +
          κ ^ 2 * ∫ x in tsupport η, (1 + ∑ a, ‖du' a x‖ ^ 2)) := by
  set S := tsupport η
  have hS : IsCompact S := hη.compact.isCompact
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ x ∈ S, ρ x ≤ M := by
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hρ.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx =>
      ((le_abs_self _).trans (hM x hx)).trans (le_max_left _ _)⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 < m ∧ ∀ x ∈ S, m ≤ ρ x := by
    rcases S.eq_empty_or_nonempty with hS0 | hS0
    · exact ⟨1, one_pos, by simp [hS0]⟩
    · obtain ⟨x, -, hx⟩ := hS.exists_isMinOn hS0 hρ.continuousOn
      exact ⟨ρ x, h0 x, hx⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ a x, |partialDeriv a η x| ≤ A := by
    choose A hA using fun a => (hη.partialDeriv a).compact.exists_bound_of_continuous
      (hη.partialDeriv a).smooth.continuous
    exact ⟨∑ a, A a, fun a x => (hA a x).trans (Finset.single_le_sum
      (fun a _ => (norm_nonneg _).trans (hA a 0)) (Finset.mem_univ a))⟩
  have hε : 0 < (1 - θ) / 4 := by linarith
  set ε := (1 - θ) / 4 with hεdef
  refine ⟨2 * (unitConstant m M A ‖D‖ ε + 2 * B * M) / ((1 - θ) * m), ε * m, by positivity,
    fun ρ' u' du' κ h' hρ' hκ hκ' hg' a => ?_⟩
  set f : R3 → H := fun x => η x • (u' x - u x) with hf
  set df : Fin 3 → R3 → H := fun a x => η x • (du' a x - du a x) +
    partialDeriv a η x • (u' x - u x) with hdf
  have hηL := IsLocalH1.of_contDiff (Ω := Set.univ) hη.smooth
  have hfL : IsLocalH1 Set.univ f df := hηL.smul isOpen_univ (h'.isLocalH1.sub h.isLocalH1)
  have hzL := hηL.smul isOpen_univ hfL
  have hout : ∀ x ∉ S, η x = 0 ∧ ∀ a, partialDeriv a η x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fun a => image_eq_zero_of_notMem_tsupport fun h3 =>
      hx (tsupport_partialDeriv η a h3)⟩
  have hf0 : ∀ x ∉ S, f x = 0 := fun x hx => by simp [hf, (hout x hx).1]
  have hdf0 : ∀ x ∉ S, ∀ a, df a x = 0 := fun x hx a => by
    simp [hdf, (hout x hx).1, (hout x hx).2 a]
  have hfc : HasCompactSupport f := hη.compact.smul_right
  have hfS : tsupport f ⊆ S := closure_mono (Function.support_smul_subset_left _ _)
  -- the integrals over the support of `η`
  have hI : ∀ {g : R3 → ℝ}, LocallyMemLp Set.univ g 1 → IntegrableOn g S := fun hg =>
    memLp_one_iff_integrable.1 (hg S (Set.subset_univ _) hS)
  have hρL : LocallyMemLp Set.univ ρ ∞ := .of_continuousOn hρ.continuousOn
  have hρL' : LocallyMemLp Set.univ ρ' ∞ := .of_continuousOn hρ'.continuousOn
  have hW : LocallyMemLp Set.univ (fun x => ∑ a, ‖du a x‖ ^ 2) 1 :=
    .sum fun a _ => (h.isLocalH1.gradient a).sq_norm
  have hW' : LocallyMemLp Set.univ (fun x => ∑ a, ‖du' a x‖ ^ 2) 1 :=
    .sum fun a _ => (h'.isLocalH1.gradient a).sq_norm
  have hF : LocallyMemLp Set.univ (fun x => ∑ a, ‖df a x‖ ^ 2) 1 :=
    .sum fun a _ => (hfL.gradient a).sq_norm
  have hf2 : LocallyMemLp Set.univ (fun x => ‖f x‖ ^ 2) ∞ := by
    simpa only [real_inner_self_eq_norm_sq] using hfL.bounded.inner hfL.bounded
  have hN : LocallyMemLp Set.univ (fun x => ‖u' x - u x‖ ^ 2) 1 :=
    (h'.isLocalH1.sub h.isLocalH1).memLp_two.sq_norm
  have i1 := hI (hρL.mul (q := 1) hF)
  have i1' := hI (hρL'.mul (q := 1) hF)
  have i2 := hI (hρL.mul (q := 1) (hW.mul (r := 1) hf2))
  have i2' := hI (hρL'.mul (q := 1) (hW'.mul (r := 1) hf2))
  have i3 := hI (hρL.mul (q := 1) (hf2.mono_exponent le_top))
  have i3' := hI (hρL'.mul (q := 1) (hf2.mono_exponent le_top))
  have i4 := hI hN
  have i5 : IntegrableOn (fun x => 1 + ∑ a, ‖du' a x‖ ^ 2) S :=
    hI ((LocallyMemLp.of_continuousOn continuousOn_const).add hW')
  have i6 := hI (h.locallyMemLp_unitDensity hρ hzL)
  have i6' := hI (h'.locallyMemLp_unitDensity hρ' hzL)
  have hs : ∀ {g : R3 → ℝ}, (∀ x ∉ S, g x = 0) → ∫ x in S, g x = ∫ x, g x := fun hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  have g1 := hg f df hfL hfc hfS
  have g1' := hg' f df hfL hfc hfS
  have e1 := h.equation _ _ hzL hη.compact.smul_right
  have e1' := h'.equation _ _ hzL hη.compact.smul_right
  rw [← hs fun x hx => by simp [hf0 x hx], ← hs fun x hx => by simp [hdf0 x hx],
    ← hs fun x hx => by simp [hf0 x hx]] at g1 g1'
  rw [← hs fun x hx => by simp [hout x hx]] at e1 e1'
  set X := ∫ x in S, ρ x * ∑ a, ‖df a x‖ ^ 2
  set I := ∫ x in S, ‖u' x - u x‖ ^ 2
  set J := ∫ x in S, (1 + ∑ a, ‖du' a x‖ ^ 2)
  have hmS := hS.measurableSet
  have hκ1 : ∀ x ∈ S, ρ' x ≤ (1 + ε) * ρ x := fun x hx => by
    have h1 := (abs_le.1 (hκ' x hx)).2
    have h2 := mul_le_mul_of_nonneg_left (hm x hx) hε.le
    linarith
  have hfle : ∀ x, ‖f x‖ ^ 2 ≤ ‖u' x - u x‖ ^ 2 := fun x => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hf, norm_smul, Real.norm_of_nonneg (hη1 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη1 x).2
  have hF0 : ∀ x, 0 ≤ ∑ a, ‖df a x‖ ^ 2 := fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have c1 : ∫ x in S, ρ' x * ∑ a, ‖df a x‖ ^ 2 ≤ (1 + ε) * X := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on i1' (i1.const_mul _) hmS fun x hx => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hκ1 x hx) (hF0 x)
  have c2 : ∫ x in S, ρ x * ‖f x‖ ^ 2 ≤ M * I := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on i3 (i4.const_mul _) hmS fun x hx =>
      mul_le_mul (hM x hx) (hfle x) (sq_nonneg _) hM0
  have c2' : ∫ x in S, ρ' x * ‖f x‖ ^ 2 ≤ 2 * M * I := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on i3' (i4.const_mul _) hmS fun x hx =>
      mul_le_mul ((hκ1 x hx).trans ?_) (hfle x) (sq_nonneg _) (by positivity)
    exact mul_le_mul (by linarith) (hM x hx) (h0 x).le zero_le_two
  have c3 : m * ∫ x, ‖df a x‖ ^ 2 ≤ X := by
    rw [← hs fun x hx => by simp [hdf0 x hx], ← integral_const_mul]
    refine setIntegral_mono_on ((hI (hfL.gradient a).sq_norm).const_mul _) i1 hmS fun x hx => ?_
    exact mul_le_mul (hm x hx) (Finset.single_le_sum (f := fun a => ‖df a x‖ ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ a)) (sq_nonneg _) (h0 x).le
  have key : X ≤ 1 / 2 * ((∫ x in S, ρ' x * ((∑ a, ‖du' a x‖ ^ 2) * ‖f x‖ ^ 2)) +
      ∫ x in S, ρ x * ((∑ a, ‖du a x‖ ^ 2) * ‖f x‖ ^ 2)) + ε * X +
      unitConstant m M A ‖D‖ ε * (I + κ ^ 2 * J) := by
    have j1 := i6'.sub i6
    have j2 := (i2'.add i2).const_mul (1 / 2)
    have j3 := i1.const_mul ε
    have j4 := (i4.add (i5.const_mul (κ ^ 2))).const_mul (unitConstant m M A ‖D‖ ε)
    have h1 := integral_mono_ae i1 (((j1.add j2).add j3).add j4)
      ((ae_restrict_iff' hmS).2 ?_)
    · refine h1.trans (le_of_eq ?_)
      rw [integral_add' ((j1.add j2).add j3) j4, integral_add' (j1.add j2) j3, integral_add' j1 j2,
        integral_sub' i6' i6, integral_const_mul, integral_add' i2' i2, integral_const_mul,
        integral_const_mul, integral_add' i4 (i5.const_mul _), integral_const_mul]
      simp only [unitDensity]
      rw [e1, e1', sub_zero, zero_add]
    · filter_upwards [h.norm_eq, h'.norm_eq] with x hx hx' hxS
      have h1 := mul_sum_sq_le_unitDensity_sub D hx hx' (fun a => du a x) (fun a => du' a x)
        (de := fun a => partialDeriv a η x) hm0 hε (hm x hxS) (hM x hxS) (hκ' x hxS)
        (hκ.trans (mul_le_of_le_one_left hm0.le (by linarith))) (by
          rw [abs_of_nonneg (hη1 x).1]; exact (hη1 x).2) fun a => hA a x
      refine h1.trans (le_of_eq ?_)
      simp only [Pi.add_apply, Pi.sub_apply, hf, hdf]
      ring
  have hI0 : 0 ≤ I := setIntegral_nonneg hmS fun x _ => sq_nonneg _
  have hJ0 : 0 ≤ κ ^ 2 * J := mul_nonneg (sq_nonneg _) (setIntegral_nonneg hmS fun x _ => by
    positivity)
  have hX0 : 0 ≤ X := setIntegral_nonneg hmS fun x _ => mul_nonneg (h0 x).le (hF0 x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (by linarith) hm0)]
  have k1 := mul_le_mul_of_nonneg_left c1 hθ.le
  have k2 := mul_le_mul_of_nonneg_left c2 hB
  have k3 := mul_le_mul_of_nonneg_left c2' hB
  have k4 := mul_le_mul_of_nonneg_left c3 (by linarith : 0 ≤ 1 - θ)
  have k5 : θ * (ε * X) ≤ ε * X := mul_le_of_le_one_left (by positivity) hθ1.le
  have k6 : 0 ≤ B * M * I := by positivity
  have k7 : 0 ≤ B * M * (κ ^ 2 * J) := by positivity
  have k8 : ε * X = (1 - θ) * X / 4 := by rw [hεdef]; ring
  have k9 : 0 ≤ (1 - θ) * X := mul_nonneg (by linarith) hX0
  linarith

end MolecularGround
