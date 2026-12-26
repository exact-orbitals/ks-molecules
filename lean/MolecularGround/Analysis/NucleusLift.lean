module

public import MolecularGround.Analysis.AnalyticEigenfunctions

/-!
# Eigenfunctions at a nucleus as functions of four variables

The map `Φ(a) = (2(a₀a₂ + a₁a₃), 2(a₁a₂ - a₀a₃), a₀² + a₁² - a₂² - a₃²)` of Kustaanheimo and Stiefel
from `ℝ⁴` onto `ℝ³` has `|Φ(a)| = |a|²` and `Δ(u ∘ Φ) = 4 |a|² (Δu) ∘ Φ`. So the equation of an
eigenfunction `u` near a nucleus at the origin becomes `Δ(u ∘ Φ) = W · (u ∘ Φ)` with an analytic
function `W`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- Four real variables. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- The map of Kustaanheimo and Stiefel. -/
def liftMap (a : R4) : R3 :=
  !₂[2 * (a 0 * a 2 + a 1 * a 3), 2 * (a 1 * a 2 - a 0 * a 3),
    a 0 ^ 2 + a 1 ^ 2 - a 2 ^ 2 - a 3 ^ 2]

/-- The partial derivatives of `Φ`. -/
def liftDeriv (a : R4) : Fin 4 → R3 :=
  ![!₂[2 * a 2, -(2 * a 3), 2 * a 0], !₂[2 * a 3, 2 * a 2, 2 * a 1],
    !₂[2 * a 0, 2 * a 1, -(2 * a 2)], !₂[2 * a 1, -(2 * a 0), -(2 * a 3)]]

lemma norm_liftMap (a : R4) : ‖liftMap a‖ = ‖a‖ ^ 2 := by
  have h : ‖liftMap a‖ ^ 2 = (‖a‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, liftMap]
    simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- Every point is `Φ(a)` for some `a`. -/
lemma exists_liftMap (y : R3) : ∃ a, liftMap a = y := by
  have hρ : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have h0 := norm_nonneg y
  have h1 : 0 ≤ ‖y‖ + y 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  rcases h1.eq_or_lt with h2 | h2
  · refine ⟨!₂[0, 0, √‖y‖, 0], ?_⟩
    have h3 : y 0 ^ 2 + y 1 ^ 2 = 0 := by nlinarith
    have h4 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have h5 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    ext i
    fin_cases i <;> simp [liftMap, h4, h5, Real.sq_sqrt h0]
    linarith
  · set s := √((‖y‖ + y 2) / 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = (‖y‖ + y 2) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨!₂[s, 0, y 0 / (2 * s), -(y 1 / (2 * s))], ?_⟩
    ext i
    fin_cases i
    · simp [liftMap]; field_simp
    · simp [liftMap]; field_simp
    · simp only [liftMap]
      simp
      have h3 : (y 0 / (2 * s)) ^ 2 + (y 1 / (2 * s)) ^ 2 = (‖y‖ - y 2) / 2 := by
        rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), mul_pow, hs2]
        linarith
      linarith

lemma contDiff_liftMap : ContDiff ℝ ∞ liftMap := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ j : Fin 4, ContDiff ℝ ∞ fun a : R4 => a j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases i
  · exact contDiff_const.mul (((h 0).mul (h 2)).add ((h 1).mul (h 3)))
  · exact contDiff_const.mul (((h 1).mul (h 2)).sub ((h 0).mul (h 3)))
  · exact ((((h 0).pow 2).add ((h 1).pow 2)).sub ((h 2).pow 2)).sub ((h 3).pow 2)

lemma partialDeriv_liftMap (a : R4) (i : Fin 4) : partialDeriv i liftMap a = liftDeriv a i := by
  have h : ∀ j : Fin 4, HasFDerivAt (fun a : R4 => a j) (EuclideanSpace.proj (𝕜 := ℝ) j) a :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h1 := (contDiff_liftMap.differentiable (by simp) a).hasFDerivAt
  have h2 : ∀ j : Fin 3, HasFDerivAt (fun a => liftMap a j) _ a := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp a h1
  have e : ∀ j : Fin 3, partialDeriv i liftMap a j =
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ liftMap a)) (EuclideanSpace.single i 1) :=
    fun j => rfl
  have e2 : ∀ L L' : R4 →L[ℝ] ℝ, L = L' →
      L (EuclideanSpace.single i 1) = L' (EuclideanSpace.single i 1) := fun _ _ h => by rw [h]
  ext j
  rw [e]
  fin_cases j
  · refine (e2 _ _ ((h2 0).unique
      ((((h 0).mul (h 2)).add ((h 1).mul (h 3))).const_mul 2))).trans ?_
    fin_cases i <;> simp [liftDeriv]
  · refine (e2 _ _ ((h2 1).unique
      ((((h 1).mul (h 2)).sub ((h 0).mul (h 3))).const_mul 2))).trans ?_
    fin_cases i <;> simp [liftDeriv]
  · refine (e2 _ _ ((h2 2).unique
      ((((h 0).pow 2).add ((h 1).pow 2)).sub ((h 2).pow 2) |>.sub ((h 3).pow 2)))).trans ?_
    fin_cases i <;> simp [liftDeriv]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma partialDeriv_comp_liftMap {u : R3 → F} (hu : ContDiff ℝ ∞ u) (i : Fin 4) (a : R4) :
    partialDeriv i (fun a => u (liftMap a)) a =
      ∑ b, liftDeriv a i b • partialDeriv b u (liftMap a) := by
  have h1 := (contDiff_liftMap.differentiable (by simp) a).hasFDerivAt
  have h2 := (hu.differentiable (by simp) (liftMap a)).hasFDerivAt
  have h3 := (h2.comp a h1).fderiv
  rw [partialDeriv]
  refine (congrArg (fun L : R4 →L[ℝ] F => L (EuclideanSpace.single i 1)) h3).trans ?_
  change fderiv ℝ u (liftMap a) (partialDeriv i liftMap a) = _
  rw [partialDeriv_liftMap]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (liftDeriv a i)]
  simp [partialDeriv]

lemma contDiff_liftDeriv (i : Fin 4) (b : Fin 3) : ContDiff ℝ ∞ fun a => liftDeriv a i b := by
  have h : ∀ j : Fin 4, ContDiff ℝ ∞ fun a : R4 => a j := angular_coord_smooth
  fin_cases i <;> fin_cases b <;> simp [liftDeriv] <;> fun_prop

lemma partialDeriv_liftDeriv (a : R4) (i : Fin 4) (b : Fin 3) :
    partialDeriv i (fun a => liftDeriv a i b) a =
      (![!₂[0, 0, 2], !₂[0, 0, 2], !₂[0, 0, -2], !₂[0, 0, -2]] : Fin 4 → R3) i b := by
  have h : ∀ (c : ℝ) (i j : Fin 4), partialDeriv i (fun a : R4 => c * a j) a =
      c * if j = i then 1 else 0 := fun c i j => by
    have h1 := partialDeriv_smul (differentiableAt_const c)
      ((angular_coord_smooth j).differentiable (by simp) a) i
    rw [angular_coord_partial] at h1
    simpa [partialDeriv] using h1
  have h' : ∀ (c : ℝ) (i j : Fin 4), partialDeriv i (fun a : R4 => -(c * a j)) a =
      -c * if j = i then 1 else 0 := fun c i j => by
    simp only [← neg_mul, h]
  fin_cases i <;> fin_cases b <;> simp [liftDeriv, h, h']

/-- **The Laplacian of `u ∘ Φ`.** -/
theorem laplacian_comp_liftMap {u : R3 → F} (hu : ContDiff ℝ ∞ u) (a : R4) :
    Δ (fun a => u (liftMap a)) a = (4 * ‖a‖ ^ 2) • Δ u (liftMap a) := by
  have hd := fun b => contDiff_partialDeriv hu b
  have hc : ∀ {v : R3 → F}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ fun a => v (liftMap a) := fun hv =>
    hv.comp contDiff_liftMap
  have hs : ∀ i b, ContDiff ℝ ∞ fun a => liftDeriv a i b • partialDeriv b u (liftMap a) :=
    fun i b => (contDiff_liftDeriv i b).smul (hc (hd b))
  have h1 : ∀ i, partialDeriv i (partialDeriv i fun a => u (liftMap a)) a = ∑ b,
      (liftDeriv a i b • (∑ c, liftDeriv a i c • partialDeriv c (partialDeriv b u) (liftMap a)) +
        partialDeriv i (fun a => liftDeriv a i b) a • partialDeriv b u (liftMap a)) := fun i => by
    rw [funext (partialDeriv_comp_liftMap hu i), partialDeriv_sum fun b _ =>
      (hs i b).differentiable (by simp) a]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_smul ((contDiff_liftDeriv i b).differentiable (by simp) a)
      ((hc (hd b)).differentiable (by simp) a), partialDeriv_comp_liftMap (hd b)]
  rw [laplacian_eq_sum_partialDeriv (hc hu), laplacian_eq_sum_partialDeriv hu]
  have h2 : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  simp only [partialDeriv_liftDeriv, h2]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, liftDeriv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  module

/-- **A function in a level near a nucleus at the origin**: after the map `Φ` it is the restriction
of a function that is holomorphic near the origin. -/
theorem IsInLevel.exists_analytic_lift {mol : Molecule} {b : ℝ} {u : R3 → ℂ}
    (hu : IsInLevel mol b u) : ∃ F : EuclideanSpace ℂ (Fin 4) → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ a in 𝓝 (0 : R4), u (liftMap a) = F (realEmbed a) := by
  obtain ⟨r, hr, hr'⟩ := mol.exists_radius
  set φ : EuclideanSpace ℂ (Fin 4) → Fin 3 → ℂ := fun z =>
    ![2 * (z 0 * z 2 + z 1 * z 3), 2 * (z 1 * z 2 - z 0 * z 3),
      z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2]
  have hφ : ∀ a j, φ (realEmbed a) j = (liftMap a j : ℂ) := fun a j => by
    fin_cases j <;> simp [φ, liftMap]
  have hφ' : ∀ j z, AnalyticAt ℂ (fun z => φ z j) z := fun j z => by
    have h := fun i => analyticAt_coord (i : Fin 4) z
    fin_cases j
    · exact analyticAt_const.mul (((h 0).mul (h 2)).add ((h 1).mul (h 3)))
    · exact analyticAt_const.mul (((h 1).mul (h 2)).sub ((h 0).mul (h 3)))
    · exact ((((h 0).pow 2).add ((h 1).pow 2)).sub ((h 2).pow 2)).sub ((h 3).pow 2)
  set P : Fin mol.numNuclei → EuclideanSpace ℂ (Fin 4) → ℂ := fun c z =>
    ∑ j, (φ z j - mol.position c j) ^ 2
  have hP : ∀ c a, P c (realEmbed a) = (dist (liftMap a) (mol.position c) ^ 2 : ℝ) := fun c a => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [P, hφ, Real.dist_eq, sq_abs]
  have h0 : liftMap 0 = 0 := norm_eq_zero.1 (by rw [norm_liftMap]; simp)
  have hP0 : ∀ c, P c 0 = (‖mol.position c‖ ^ 2 : ℝ) := fun c => by
    have := hP c 0
    rwa [map_zero, h0, dist_zero_left] at this
  have h1 := fun c (hc : c ∈ mol.others) => exists_analytic_inv (P := P c) (z := 0)
    (Finset.analyticAt_fun_sum _ fun j _ => ((hφ' j _).sub analyticAt_const).pow 2)
    (by linarith [hr' c hc] : 0 < ‖mol.position c‖) (hP0 c)
  set W : EuclideanSpace ℂ (Fin 4) → ℂ := fun z => -8 * (mol.originCharge + (∑ i, z i ^ 2) *
    (∑ c ∈ mol.others, mol.charge c * P c z ^ (-(1 / 2) : ℂ) + b))
  have h2 : ∀ a, a ≠ 0 →
      W (realEmbed a) = ((4 * ‖a‖ ^ 2 * (-2 * (mol.potential (liftMap a) + b)) : ℝ) : ℂ) := by
    intro a ha
    have h3 : ∑ c with mol.position c = 0, mol.charge c / dist (liftMap a) (mol.position c) =
        mol.originCharge / ‖a‖ ^ 2 := by
      rw [Molecule.originCharge, Finset.sum_div]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [(Finset.mem_filter.1 hc).2, dist_zero_right, norm_liftMap]
    have h4 : ‖a‖ ^ 2 * (mol.originCharge / ‖a‖ ^ 2) = mol.originCharge :=
      mul_div_cancel₀ _ (by positivity)
    have h5 : ∑ i, (realEmbed a) i ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have h6 : 4 * ‖a‖ ^ 2 * (-2 * (mol.potential (liftMap a) + b)) =
        -8 * (mol.originCharge + ‖a‖ ^ 2 *
          (∑ c ∈ mol.others, mol.charge c * (dist (liftMap a) (mol.position c))⁻¹ + b)) := by
      rw [Molecule.potential, mol.sum_eq, h3]
      simp only [div_eq_mul_inv] at h4 ⊢
      linear_combination (-8) * h4
    rw [h6]
    simp only [W, h5]
    rw [Finset.sum_congr rfl fun c hc => by rw [(h1 c hc).2 _ _ dist_nonneg (hP c a)]]
    push_cast
    rfl
  have h7 : AnalyticAt ℂ W (realEmbed 0) := by
    rw [map_zero]
    exact analyticAt_const.mul (analyticAt_const.add
      ((Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_coord i _).pow 2).mul
        ((Finset.analyticAt_fun_sum _ fun c hc => analyticAt_const.mul (h1 c hc).1).add
          analyticAt_const)))
  obtain ⟨ρ, hρ, h8⟩ := Metric.eventually_nhds_iff_ball.1 h7.eventually_analyticAt
  set s := min (ρ / 2) (√r)
  have hs : 0 < s := by positivity
  have hc : Continuous fun a => u (liftMap a) := hu.continuous.comp contDiff_liftMap.continuous
  have h9 : ContinuousOn (fun a => W (realEmbed a)) (closedBall 0 s) := fun a ha =>
    ((h8 _ (realEmbed_ball (closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hρ)) ha))).continuousAt.comp
        realEmbed.continuous.continuousAt).continuousWithinAt
  have h10 : ∀ a ∈ ball (0 : R4) s \ {0}, ∀ c, liftMap a ≠ mol.position c := fun a ha c h => by
    have h11 : ‖a‖ ^ 2 < r := by
      rw [← Real.sq_sqrt hr.le]
      exact pow_lt_pow_left₀ ((mem_ball_zero_iff.1 ha.1).trans_le (min_le_right _ _))
        (norm_nonneg _) two_ne_zero
    have h12 : ‖mol.position c‖ = ‖a‖ ^ 2 := by rw [← h, norm_liftMap]
    have h13 : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha.2; positivity
    have := hr' c (Finset.mem_filter.2 ⟨Finset.mem_univ _, norm_pos_iff.1 (by rw [h12]; exact h13)⟩)
    linarith
  have h11 : HasWeakLaplacianIn (ball 0 s \ {0}) (fun a => u (liftMap a))
      fun a => W (realEmbed a) * u (liftMap a) := by
    have h12 : ∀ a ∈ ball (0 : R4) s \ {0}, ∃ v : R3 → ℂ, ContDiff ℝ ∞ v ∧
        v =ᶠ[𝓝 (liftMap a)] u := fun a ha =>
      scalar_local_extension (Set.finite_range mol.position).isClosed.isOpen_compl
        (fun y hy => (hu.exists_analytic fun c hc => hy ⟨c, hc.symm⟩).choose_spec.2.2.1
          |>.contDiffWithinAt) (fun ⟨c, hc⟩ => h10 a ha c hc.symm)
    refine hasWeakLaplacianIn_of_contDiffOn (isOpen_ball.sdiff isClosed_singleton)
      (fun a ha => ?_) (fun a ha => ?_)
    all_goals
      obtain ⟨v, hv, hv'⟩ := h12 a ha
      have h13 : (fun a => v (liftMap a)) =ᶠ[𝓝 a] fun a => u (liftMap a) :=
        hv'.comp_tendsto contDiff_liftMap.continuous.continuousAt
    · exact ((hv.comp contDiff_liftMap).contDiffAt.congr_of_eventuallyEq h13.symm).contDiffWithinAt
    · obtain ⟨-, -, -, -, h14⟩ := hu.exists_analytic (h10 a ha)
      rw [← scalar_laplacian_congr h13, laplacian_comp_liftMap hv, scalar_laplacian_congr hv', h14,
        h2 a ha.2, Complex.real_smul]
      push_cast
      ring
  obtain ⟨F, hF, hF', -⟩ := exists_analytic_of_hasWeakLaplacianIn hc (ball_mem_nhds _ hs) h7
    (h11.of_diff_singleton hc.continuousOn (h9.mul hc.continuousOn))
  exact ⟨F, by rwa [map_zero] at hF, hF'⟩

end MolecularGround
