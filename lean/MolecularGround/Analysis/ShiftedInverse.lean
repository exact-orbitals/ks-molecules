module

public import MolecularGround.Analysis.SobolevSpace
public import MolecularGround.Analysis.Factors
public import MolecularGround.Analysis.GradientBound
public import MolecularGround.Analysis.SecondOrder
public import MolecularGround.FormalSolutions
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The inverse of `h + c` for one electron

For a large constant `c` the operator `h + c` of one electron has a bounded positive inverse `B` on
`L²` (`exists_isShiftedInverse`). The form of `h + c` on `H¹(ℝ³)` is bounded and coercive by the
inequality of Hardy, so `B = J T⁻¹ J†` with the embedding `J` of `H¹` into `L²`. The functions
`B f` are in `H²`. A function `u` in `L²` with `(h + c) u = f` in the weak sense is `B f`: the
difference is orthogonal to `(h + c) φ` for all test functions `φ`, so for all `φ` in `H²`, and
these functions are all of `L²`.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public section

namespace MolecularGround

section Form

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **The inverse of a coercive form** `T` on a space `V` that is embedded into `H`. -/
lemma exists_inverse_of_coercive (J : V →L[𝕜] H) (T : V →L[𝕜] V) (hT : T.IsSymmetric) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : ∀ y, a * ‖y‖ ^ 2 + b * ‖J y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜) :
    ∃ B : H →L[𝕜] H, B.IsPositive ∧ ‖B‖ ≤ 1 / b ∧ ∀ f, ∃ y, B f = J y ∧ T y = adjoint J f := by
  obtain ⟨S, hS⟩ : IsUnit T := isUnit_of_forall_le_norm_inner_map T (c := ⟨a, ha.le⟩) ha
    fun y => by
      have h1 := (h y).trans (RCLike.re_le_norm _)
      have h2 : 0 ≤ b * ‖J y‖ ^ 2 := by positivity
      change ‖y‖ ^ 2 * a ≤ _
      linarith
  have hS1 : ∀ x, T ((↑S⁻¹ : V →L[𝕜] V) x) = x := fun x => by
    rw [← hS]
    exact DFunLike.congr_fun S.mul_inv x
  have hpos : (↑S⁻¹ : V →L[𝕜] V).IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have h1 := hT ((↑S⁻¹ : V →L[𝕜] V) x) ((↑S⁻¹ : V →L[𝕜] V) y)
      change ⟪T _, _⟫_𝕜 = ⟪_, T _⟫_𝕜 at h1
      rw [hS1, hS1] at h1
      exact h1.symm
    · have h1 := h ((↑S⁻¹ : V →L[𝕜] V) x)
      rw [hS1, ← inner_conj_symm, RCLike.conj_re] at h1
      exact le_trans (by positivity) h1
  refine ⟨J ∘L (↑S⁻¹ : V →L[𝕜] V) ∘L adjoint J, hpos.conj_adjoint J,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_,
    fun f => ⟨(↑S⁻¹ : V →L[𝕜] V) (adjoint J f), rfl, hS1 _⟩⟩
  set y := (↑S⁻¹ : V →L[𝕜] V) (adjoint J f) with hy
  change ‖J y‖ ≤ _
  have h1 := h y
  rw [hy, hS1, ← hy, adjoint_inner_left] at h1
  have h2 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) f (J y))
  have h3 : 0 ≤ a * ‖y‖ ^ 2 := by positivity
  rcases (norm_nonneg (J y)).eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hb]
    nlinarith

/-- **The inverse of a coercive form with a perturbation** `W`. -/
lemma exists_inverse_of_perturbation (J W : V →L[𝕜] H) (hW : ∀ x y, ⟪J x, W y⟫_𝕜 = ⟪W x, J y⟫_𝕜)
    {C c : ℝ} (hC : 0 ≤ C) (hWn : ∀ y, ‖W y‖ ^ 2 ≤ C * ‖y‖ ^ 2) (hc : 1 + 2 * C ≤ c) :
    ∃ B : H →L[𝕜] H, B.IsPositive ∧ ‖B‖ ≤ 2 / c ∧ ∀ f, ∃ y, B f = J y ∧
      ∀ x, ((1 / 2 : ℝ) : 𝕜) * ⟪x, y⟫_𝕜 + ((c - 1 / 2 : ℝ) : 𝕜) * ⟪J x, J y⟫_𝕜 - ⟪J x, W y⟫_𝕜 =
        ⟪J x, f⟫_𝕜 := by
  let T : V →L[𝕜] V := ((1 / 2 : ℝ) : 𝕜) • .id 𝕜 V +
    ((c - 1 / 2 : ℝ) : 𝕜) • (adjoint J ∘L J) - adjoint J ∘L W
  have hT : ∀ x y, ⟪x, T y⟫_𝕜 = ((1 / 2 : ℝ) : 𝕜) * ⟪x, y⟫_𝕜 +
      ((c - 1 / 2 : ℝ) : 𝕜) * ⟪J x, J y⟫_𝕜 - ⟪J x, W y⟫_𝕜 := fun x y => by
    simp only [T, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, comp_apply,
      inner_sub_right, inner_add_right, inner_smul_right, adjoint_inner_right]
  have hTs : T.IsSymmetric := fun x y => by
    change ⟪T x, y⟫_𝕜 = ⟪x, T y⟫_𝕜
    rw [← inner_conj_symm, hT, hT, hW y x]
    simp only [map_sub, map_add, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  have hco : ∀ y, 1 / 4 * ‖y‖ ^ 2 + c / 2 * ‖J y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_𝕜 := fun y => by
    have h1 : RCLike.re ⟪T y, y⟫_𝕜 =
        1 / 2 * ‖y‖ ^ 2 + (c - 1 / 2) * ‖J y‖ ^ 2 - RCLike.re ⟪J y, W y⟫_𝕜 := by
      rw [← inner_conj_symm, RCLike.conj_re, hT, map_sub, map_add, RCLike.re_ofReal_mul,
        RCLike.re_ofReal_mul, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    have h2 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) (J y) (W y))
    have h3 : ‖W y‖ ≤ √C * ‖y‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt hC]
      exact hWn y
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (J y))
    nlinarith [sq_nonneg (‖y‖ / 2 - √C * ‖J y‖), Real.sq_sqrt hC, sq_nonneg ‖J y‖]
  obtain ⟨B, hB, hBn, hBf⟩ := exists_inverse_of_coercive J T hTs (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith : 0 < c / 2) hco
  refine ⟨B, hB, hBn.trans_eq (by rw [one_div_div]), fun f => ?_⟩
  obtain ⟨y, hy, hyT⟩ := hBf f
  exact ⟨y, hy, fun x => by rw [← hT, hyT, adjoint_inner_right]⟩

end Form

variable {mol : Molecule}

/-- The product with the potential is bounded by the gradient. -/
lemma exists_potential_bound (mol : Molecule) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (f : R3 → F)
      (g : Fin 3 → R3 → F), HasH1Gradient f g →
      MemLp (fun y => mol.potential y • f y) 2 volume ∧
        ∫ y, ‖mol.potential y • f y‖ ^ 2 ≤ C * ∑ i, ∫ y, ‖g i y‖ ^ 2 := by
  refine ⟨Fintype.card (Fin mol.numNuclei) * ∑ a, mol.charge a ^ 2 * 4,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => by positivity),
    fun F _ _ _ f g h => ?_⟩
  have h1 := fun a => h.hardy isRelative_id (mol.position a)
  simp only [ContinuousLinearMap.id_apply, id] at h1
  have h2 : ∀ y, mol.potential y • f y =
      ∑ a, mol.charge a • ‖y - mol.position a‖⁻¹ • f y := fun y => by
    simp only [Molecule.potential, dist_eq_norm, Finset.sum_smul, smul_smul, div_eq_mul_inv]
  have h3 := fun a => (h1 a).1.const_smul (mol.charge a)
  simp only [h2]
  refine ⟨memLp_finsetSum _ fun a _ => h3 a, (integral_sq_norm_sum_le h3).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  simp only [Pi.smul_apply, norm_smul (mol.charge a), mul_pow, Real.norm_eq_abs (mol.charge a),
    sq_abs]
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 a).2 (sq_nonneg _)

/-- `u`, with the gradient `g`, solves `(h + c) u = f` in the sense of forms on `H¹`. -/
structure IsFormSolution {𝕜 : Type} [RCLike 𝕜] (mol : Molecule) (c : ℝ) (f u : R3 → 𝕜)
    (g : Fin 3 → R3 → 𝕜) : Prop where
  hasH1Gradient : HasH1Gradient u g
  form : ∀ v dv, HasH1Gradient v dv →
    ((1 / 2 : ℝ) : 𝕜) * (∑ i, ∫ y, ⟪dv i y, g i y⟫_𝕜) + (c : 𝕜) * (∫ y, ⟪v y, u y⟫_𝕜) -
      ∫ y, ⟪v y, mol.potential y • u y⟫_𝕜 = ∫ y, ⟪v y, f y⟫_𝕜

/-- The operator `B = (h + c)⁻¹` on `L²`, as the solution of the equation of forms. -/
lemma exists_solutionOperator (𝕜 : Type) [RCLike 𝕜] {C c : ℝ} (hC : 0 ≤ C)
    (hV : ∀ (f : R3 → 𝕜) (g : Fin 3 → R3 → 𝕜), HasH1Gradient f g →
      MemLp (fun y => mol.potential y • f y) 2 volume ∧
        ∫ y, ‖mol.potential y • f y‖ ^ 2 ≤ C * ∑ i, ∫ y, ‖g i y‖ ^ 2)
    (hc : 1 + 2 * C ≤ c) :
    ∃ B : Lp 𝕜 2 (volume : Measure R3) →L[𝕜] Lp 𝕜 2 volume, B.IsPositive ∧ ‖B‖ ≤ 2 / c ∧
      ∀ f : Lp 𝕜 2 (volume : Measure R3), ∃ g, IsFormSolution mol c f (B f) g := by
  obtain ⟨V, _, _, _, J, -, hJ, hJV, hin⟩ := exists_sobolevSpace 𝕜
  choose G hG using hJ
  have hsq : ∀ y, ‖y‖ ^ 2 = ‖J y‖ ^ 2 + ∑ i, ∫ x, ‖G y i x‖ ^ 2 := fun y => by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    have h1 := congrArg RCLike.re (hin (hG y) (hG y) .rfl .rfl)
    have h2 : ∀ a : 𝕜, ⟪a, a⟫_𝕜 = ((‖a‖ ^ 2 : ℝ) : 𝕜) := fun a => by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    simp only [h2, ← RCLike.ofReal_sum, integral_ofReal, ← RCLike.ofReal_add,
      RCLike.ofReal_re] at h1
    rw [h1, integral_finsetSum _ fun i _ =>
      ((hG y).memLp_gradient i).integrable_norm_pow two_ne_zero, Lp.norm_def,
      toReal_eLpNorm_sq (Lp.memLp _)]
  -- the potential as an operator
  have hW : ∃ W : V →L[𝕜] Lp 𝕜 2 (volume : Measure R3), ∀ y,
      W y =ᵐ[volume] (fun x => mol.potential x • J y x) ∧ ‖W y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
    have h1 := fun y => hV _ _ (hG y)
    let W : V →ₗ[𝕜] Lp 𝕜 2 (volume : Measure R3) :=
      { toFun y := (h1 y).1.toLp
        map_add' y y' := by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          rw [map_add]
          filter_upwards [Lp.coeFn_add (J y) (J y')] with x hx
          rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
        map_smul' c y := by
          rw [← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul c (J y)] with x hx
          rw [hx, Pi.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_comm] }
    have h2 : ∀ y, ‖W y‖ ^ 2 ≤ C * ‖y‖ ^ 2 := fun y => by
      change ‖(h1 y).1.toLp‖ ^ 2 ≤ _
      rw [Lp.norm_toLp, toReal_eLpNorm_sq (h1 y).1]
      refine (h1 y).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [hsq]
      linarith [sq_nonneg ‖J y‖]
    refine ⟨W.mkContinuous √C fun y => ?_, fun y => ⟨(h1 y).1.coeFn_toLp, h2 y⟩⟩
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hC]
    exact h2 y
  obtain ⟨W, hW⟩ := hW
  have hWs : ∀ x y, ⟪J x, W y⟫_𝕜 = ⟪W x, J y⟫_𝕜 := fun x y => by
    rw [inner_eq_integral_of_ae .rfl (hW y).1, inner_eq_integral_of_ae (hW x).1 .rfl]
    simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, inner_smul_left,
      RCLike.conj_ofReal]
  obtain ⟨B, hB, hBn, hBf⟩ := exists_inverse_of_perturbation J W hWs hC (fun y => (hW y).2) hc
  refine ⟨B, hB, hBn, fun f => ?_⟩
  obtain ⟨y, hy, hyT⟩ := hBf f
  rw [hy]
  refine ⟨G y, hG y, fun v dv hv => ?_⟩
  obtain ⟨x, hx⟩ := hJV _ _ hv
  have e1 : ∀ {a : Lp 𝕜 2 (volume : Measure R3)} {w : R3 → 𝕜}, a =ᵐ[volume] w →
      ⟪J x, a⟫_𝕜 = ∫ z, ⟪v z, w z⟫_𝕜 := inner_eq_integral_of_ae hx
  have h1 := hyT x
  rw [e1 .rfl, e1 (hW y).1, e1 .rfl, hin hv (hG y) hx .rfl,
    integral_finsetSum _ fun i _ => (L2.integrable_inner (𝕜 := 𝕜) ((hv.memLp_gradient i).toLp _)
      (((hG y).memLp_gradient i).toLp _)).congr <| by
        filter_upwards [(hv.memLp_gradient i).coeFn_toLp, ((hG y).memLp_gradient i).coeFn_toLp]
          with x h1 h2
        rw [h1, h2]] at h1
  rw [← h1]
  push_cast
  ring

/-- A solution of the equation of forms is in `H²`. -/
lemma IsFormSolution.hasH2Laplacian {𝕜 : Type} [RCLike 𝕜] {c : ℝ} {u f : R3 → 𝕜}
    {g : Fin 3 → R3 → 𝕜} (h : IsFormSolution mol c f u g) (hf : MemLp f 2 volume) :
    HasH2Laplacian u g fun y =>
      (2 * c) • u y - (2 : ℝ) • mol.potential y • u y - (2 : ℝ) • f y := by
  have hu := h.hasH1Gradient
  obtain ⟨C, -, hV⟩ := exists_potential_bound mol
  have hVu := (hV 𝕜 u g hu).1
  have h1 := hu.memLp.const_smul (2 * c)
  have h2 := hVu.const_smul (2 : ℝ)
  have h3 := hf.const_smul (2 : ℝ)
  refine ⟨hu, (h1.sub h2).sub h3, fun η hη => ?_⟩
  have h4 := h.form _ _ (hη.hasH1Gradient.clm (RCLike.ofRealCLM (K := 𝕜)))
  have e1 : ∀ (r : ℝ) (a : 𝕜), ⟪RCLike.ofRealCLM (K := 𝕜) r, a⟫_𝕜 = r • a := fun r a => by
    rw [RCLike.ofRealCLM_apply, RCLike.inner_apply, RCLike.conj_ofReal,
      RCLike.real_smul_eq_coe_mul, mul_comm]
  simp only [e1] at h4
  have e2 : ∫ z, Δ η z • u z = -∑ i, ∫ z, partialDeriv i η z • g i z := by
    simp only [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_smul]
    rw [integral_finsetSum _ fun i _ => L2Limit.integrable_smul
      ((hη.partialDeriv i).partialDeriv i).memLp hu.memLp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hu.weak _ (hη.partialDeriv i) i
  have j1 : Integrable fun z => (2 * c) • η z • u z :=
    (L2Limit.integrable_smul hη.memLp hu.memLp).smul (2 * c)
  have j2 : Integrable fun z => (2 : ℝ) • η z • mol.potential z • u z :=
    (L2Limit.integrable_smul hη.memLp hVu).smul (2 : ℝ)
  have j3 : Integrable fun z => (2 : ℝ) • η z • f z :=
    (L2Limit.integrable_smul hη.memLp hf).smul (2 : ℝ)
  have j4 : Integrable fun z => (2 * c) • η z • u z - (2 : ℝ) • η z • mol.potential z • u z :=
    j1.sub j2
  have e3 : ∫ z, η z • ((2 * c) • u z - (2 : ℝ) • mol.potential z • u z - (2 : ℝ) • f z) =
      (2 * c) • (∫ z, η z • u z) - (2 : ℝ) • (∫ z, η z • mol.potential z • u z) -
        (2 : ℝ) • ∫ z, η z • f z := by
    rw [← integral_smul, ← integral_smul, ← integral_smul, ← integral_sub j1 j2,
      ← integral_sub j4 j3]
    exact integral_congr_ae (ae_of_all _ fun z => by module)
  rw [e2, e3, ← h4]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

/-- `(h + c) η` for a test function `η` is in `L²`. -/
lemma IsTest.memLp_oneElectron {η : R3 → ℝ} (hη : IsTest η) (mol : Molecule) (c : ℝ) :
    MemLp (fun y => mol.oneElectron η y + c * η y) 2 volume := by
  obtain ⟨C, -, hV⟩ := exists_potential_bound mol
  have h1 := (hV ℝ _ _ hη.hasH1Gradient).1
  exact ((hη.laplacian.memLp.const_mul (-(1 / 2))).sub h1).add (hη.memLp.const_mul c)

/-- A real function in `L²` with `(h + c) d = 0` in the weak sense is zero. -/
lemma ae_eq_zero_of_weak {C c : ℝ} (hC : 0 ≤ C)
    (hV : ∀ (f : R3 → ℝ) (g : Fin 3 → R3 → ℝ), HasH1Gradient f g →
      MemLp (fun y => mol.potential y • f y) 2 volume ∧
        ∫ y, ‖mol.potential y • f y‖ ^ 2 ≤ C * ∑ i, ∫ y, ‖g i y‖ ^ 2)
    (hc : 1 + 2 * C ≤ c) {d : R3 → ℝ} (hd : MemLp d 2 volume)
    (h : ∀ η : R3 → ℝ, IsTest η → ∫ y, d y * (mol.oneElectron η y + c * η y) = 0) :
    d =ᵐ[volume] 0 := by
  -- the solution `φ` of `(h + c) φ = d` and test functions that converge to it
  obtain ⟨B, -, -, hB⟩ := exists_solutionOperator ℝ hC hV hc
  obtain ⟨g, hφ⟩ := hB hd.toLp
  set φ := B hd.toLp
  have hg := hφ.hasH1Gradient
  obtain ⟨u, k, hu, hl⟩ := (hφ.hasH2Laplacian (Lp.memLp _)).exists_testLimit
  have h1 : L2Limit Set.univ (fun k y => mol.potential y • u k y)
      fun y => mol.potential y • φ y := by
    have h2 := fun k => (hu.isTest k).hasH1Gradient.sub hg
    refine .of_integral_sq_sub (fun k => (hV _ _ (hu.isTest k).hasH1Gradient).1) (hV _ _ hg).1 ?_
    have h3 := (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
      (hu.gradient i).tendsto_integral_sq_sub).const_mul C
    rw [Finset.sum_const_zero, mul_zero] at h3
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) h3
    simpa only [smul_sub] using (hV _ _ (h2 k)).2
  have h2 := ((hu.laplacian.const_smul (-(1 / 2))).add (h1.const_smul (-1))).add
    (hu.limit.const_smul c)
  have h3 := h2.tendsto_integral_smul hd
  have h4 : ∀ k, ∫ y, d y • ((-(1 / 2) : ℝ) • Δ (u k) y + (-1 : ℝ) • mol.potential y • u k y +
      c • u k y) = 0 := fun k => by
    rw [← h _ (hu.isTest k)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Molecule.oneElectron, smul_eq_mul]
    ring
  simp only [h4] at h3
  have h5 := tendsto_nhds_unique tendsto_const_nhds h3
  have h6 : ∫ y, d y ^ 2 = 0 := by
    rw [h5]
    refine integral_congr_ae ?_
    filter_upwards [hl, hd.coeFn_toLp] with y h7 h8
    rw [← h7, h8]
    simp only [smul_eq_mul]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hd.integrable_sq).1 h6]
    with y hy
  simpa using hy

/-- `B` is the inverse of `h + c` on `L²`. -/
structure IsShiftedInverse (mol : Molecule) (c : ℝ)
    (B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)) : Prop where
  isPositive : B.IsPositive
  norm_le : ‖B‖ ≤ 2 / c
  /-- `B f` is the only solution of `(h + c) u = f` in the weak sense. -/
  eq_iff : ∀ f u, B f = u ↔ ∀ η : R3 → ℝ, IsTest η →
    ∫ y, (mol.oneElectron η y + c * η y) • u y = ∫ y, η y • f y
  /-- `B f` solves the equation of forms, so it is in `H²`. -/
  exists_isFormSolution : ∀ f : Lp ℂ 2 (volume : Measure R3), ∃ g, IsFormSolution mol c f (B f) g

/-- **The inverse of `h + c`** exists for all large `c`. -/
theorem exists_isShiftedInverse (mol : Molecule) :
    ∃ c₀ > 0, ∀ c ≥ c₀, ∃ B, IsShiftedInverse mol c B := by
  obtain ⟨C, hC, hV⟩ := exists_potential_bound mol
  refine ⟨1 + 2 * C, by positivity, fun c hc => ?_⟩
  obtain ⟨B, hB, hBn, hBf⟩ := exists_solutionOperator ℂ hC (hV ℂ) hc
  have hw : ∀ f (η : R3 → ℝ), IsTest η →
      ∫ y, (mol.oneElectron η y + c * η y) • B f y = ∫ y, η y • f y := fun f η hη => by
    obtain ⟨g, hg⟩ := hBf f
    replace hg := hg.hasH2Laplacian (Lp.memLp f)
    have i1 := L2Limit.integrable_smul hη.laplacian.memLp hg.hasH1Gradient.memLp
    have i2 := L2Limit.integrable_smul hη.memLp hg.memLp_laplacian
    have h3 := congrArg ((1 / 2 : ℝ) • ·) (sub_eq_zero.2 (hg.weak η hη))
    simp only [smul_zero] at h3
    rw [← sub_eq_zero, ← neg_eq_zero, ← h3, ← integral_sub i1 i2, ← integral_smul,
      ← integral_sub (L2Limit.integrable_smul (hη.memLp_oneElectron mol c) (Lp.memLp _))
        (L2Limit.integrable_smul hη.memLp (Lp.memLp f)), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Molecule.oneElectron]
    module
  refine ⟨B, hB, hBn, fun f u => ⟨fun h => h ▸ hw f, fun hu => ?_⟩, hBf⟩
  -- the difference of two solutions
  set d : R3 → ℂ := fun y => u y - B f y with hd
  have hdL : MemLp d 2 volume := (Lp.memLp u).sub (Lp.memLp _)
  have h3 : ∀ η : R3 → ℝ, IsTest η → ∫ y, (mol.oneElectron η y + c * η y) • d y = 0 :=
    fun η hη => by
      have hηL := hη.memLp_oneElectron mol c
      simp only [hd, smul_sub]
      rw [integral_sub (L2Limit.integrable_smul hηL (Lp.memLp _))
        (L2Limit.integrable_smul hηL (Lp.memLp _)), hu η hη, hw f η hη, sub_self]
  have h4 : ∀ L : ℂ →L[ℝ] ℝ, (fun y => L (d y)) =ᵐ[volume] 0 := fun L =>
    ae_eq_zero_of_weak hC (hV ℝ) hc (L.comp_memLp' hdL) fun η hη => by
      have h5 := congrArg L (h3 η hη)
      rw [← L.integral_comp_comm (L2Limit.integrable_smul (hη.memLp_oneElectron mol c) hdL),
        map_zero] at h5
      rw [← h5]
      exact integral_congr_ae (ae_of_all _ fun y => by
        simp only [map_smul, smul_eq_mul, mul_comm])
  refine Lp.ext ?_
  filter_upwards [h4 Complex.reCLM, h4 Complex.imCLM] with y h5 h6
  exact (sub_eq_zero.1 (Complex.ext h5 h6 : d y = 0)).symm

end MolecularGround
