module

public import MolecularGround.Analysis.CurveCoulomb
public import MolecularGround.Analysis.Rotations
public import MolecularGround.Analysis.TurnedSolution

/-!
# The Coulomb energy at complex scales

The Coulomb energy when electron `j` is at the position `y`, the others are at the complex positions
`κx`, and `x` is much larger than `y` (`fastEnergy`). It is `-Z / |y|` up to terms of the order
`1 / |x|` and `1 / |y|²` (`exists_fastEnergy_bound`), and it does not change under rotations of the
whole picture (`complexEnergy_turn`).
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n}

/-- The complex position with electron `j` at its place and the others multiplied by `κ`. -/
def fastPoint (j : Fin n) (κ : ℂ) (x : Config n) (p : Fin n × Fin 3) : ℂ :=
  (if p.1 = j then 1 else κ) * x p

/-- The molecule after a rotation. -/
def Molecule.turn (mol : Molecule) (T : R3 ≃ₗᵢ[ℝ] R3) : Molecule where
  numNuclei := mol.numNuclei
  position b := T (mol.position b)
  charge := mol.charge
  position_injective := T.injective.comp mol.position_injective
  charge_pos := mol.charge_pos

/-! ## Inverse distances -/

lemma sum_mul_sub_mul_sq (α β : ℂ) (x y : R3) : ∑ k, (α * x k - β * y k) ^ 2 =
    α ^ 2 * (‖x‖ ^ 2 : ℝ) - 2 * α * β * (⟪x, y⟫_ℝ : ℝ) + β ^ 2 * (‖y‖ ^ 2 : ℝ) := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  push_cast
  ring

lemma complexInverseDistance_comm (a b : Fin 3 → ℂ) :
    complexInverseDistance a b = complexInverseDistance b a := by
  simp only [complexInverseDistance]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

lemma complexInverseDistance_map (α β : ℂ) (T : R3 ≃ₗᵢ[ℝ] R3) (x y : R3) :
    complexInverseDistance (fun k => α * T x k) (fun k => β * T y k) =
      complexInverseDistance (fun k => α * x k) fun k => β * y k := by
  simp only [complexInverseDistance, sum_mul_sub_mul_sq, T.norm_map, T.inner_map_map]

lemma norm_complexInverseDistance_le {a b : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r)
    (h : r ^ 2 ≤ ‖∑ k, (a k - b k) ^ 2‖) : ‖complexInverseDistance a b‖ ≤ 1 / r := by
  have h2 : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [complexInverseDistance, h2, Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _),
    ← Real.sqrt_eq_rpow, one_div]
  exact inv_anti₀ hr (Real.le_sqrt_of_sq_le h)

/-- One position is much larger than the other. -/
lemma norm_complexInverseDistance_mul_le {α β : ℂ} {x y : R3} (h0 : 0 < ‖α‖ * ‖x‖)
    (h : 4 * (‖β‖ * ‖y‖) ≤ ‖α‖ * ‖x‖) :
    ‖complexInverseDistance (fun k => α * x k) fun k => β * y k‖ ≤ 2 / (‖α‖ * ‖x‖) := by
  have h1 := norm_complexInverseDistance_le (a := fun k => α * x k) (b := fun k => β * y k)
    (r := ‖α‖ * ‖x‖ / 2) (by positivity) ?_
  · exact h1.trans_eq (by field_simp)
  rw [sum_mul_sub_mul_sq]
  have e1 : ‖α ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ = (‖α‖ * ‖x‖) ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  have e2 : ‖β ^ 2 * ((‖y‖ ^ 2 : ℝ) : ℂ)‖ = (‖β‖ * ‖y‖) ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  have e3 : ‖2 * α * β * ((⟪x, y⟫_ℝ : ℝ) : ℂ)‖ ≤ 2 * (‖α‖ * ‖x‖) * (‖β‖ * ‖y‖) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat]
    calc _ ≤ 2 * ‖α‖ * ‖β‖ * (‖x‖ * ‖y‖) := by gcongr; exact norm_inner_le_norm x y
      _ = _ := by ring
  have h2 := norm_sub_le_norm_add (α ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ) -
    2 * α * β * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) (β ^ 2 * ((‖y‖ ^ 2 : ℝ) : ℂ))
  have h3 := norm_sub_norm_le (α ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ)) (2 * α * β * ((⟪x, y⟫_ℝ : ℝ) : ℂ))
  rw [e1] at h3
  rw [e2] at h2
  have h4 : 0 ≤ ‖β‖ * ‖y‖ := by positivity
  nlinarith

/-! ## The energy -/

lemma complexEnergy_fastPoint (mol : Molecule) (κ : ℂ) (x : Config n) :
    mol.complexEnergy (fastPoint j κ x) =
      -(∑ i, ∑ b, mol.charge b * complexInverseDistance
          (fun k => (if i = j then 1 else κ) * pos x i k) fun k => 1 * mol.position b k) +
        ∑ i, ∑ l, if i < l then complexInverseDistance
          (fun k => (if i = j then 1 else κ) * pos x i k)
            fun k => (if l = j then 1 else κ) * pos x l k else 0 := by
  simp only [one_mul]
  rfl

/-- **Rotations.** -/
lemma complexEnergy_turn (mol : Molecule) (T : R3 ≃ₗᵢ[ℝ] R3) (κ : ℂ) (x : Config n) :
    (mol.turn T).complexEnergy (fastPoint j κ (turn T x)) =
      mol.complexEnergy (fastPoint j κ x) := by
  rw [complexEnergy_fastPoint, complexEnergy_fastPoint]
  simp only [pos_turn, Molecule.turn, complexInverseDistance_map]
  rfl

lemma measurable_complexEnergy_fastPoint (mol : Molecule) (κ : ℂ) :
    Measurable fun x : Config n => mol.complexEnergy (fastPoint j κ x) := by
  have h1 : ∀ i k, Measurable fun x : Config n => (pos x i k : ℂ) := fun i k =>
    (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ k).comp (continuous_pos i))).measurable
  simp only [complexEnergy_fastPoint, complexInverseDistance]
  refine .add (.neg (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun b _ =>
    .const_mul (.pow_const (Finset.measurable_sum _ fun k _ => .pow_const
      (((h1 i k).const_mul _).sub measurable_const) _) _) _)) ?_
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ => ?_
  by_cases hil : i < l
  · simp only [hil, ite_true]
    exact .pow_const (Finset.measurable_sum _ fun k _ => .pow_const
      (((h1 i k).const_mul _).sub ((h1 l k).const_mul _)) _) _
  · simp only [hil, ite_false]
    exact measurable_const

/-- The energy for the slope `t`. For negative slopes it is the complex conjugate. -/
def fastEnergy (mol : Molecule) (j : Fin n) (t : ℝ) (x : Config n) : ℂ :=
  if 0 ≤ t then mol.complexEnergy (fastPoint j (1 - t * Complex.I) x)
  else conj (mol.complexEnergy (fastPoint j (1 + t * Complex.I) x))

lemma measurable_fastEnergy (mol : Molecule) (t : ℝ) : Measurable (fastEnergy mol j t) := by
  unfold fastEnergy
  split_ifs
  · exact measurable_complexEnergy_fastPoint mol _
  · exact Complex.continuous_conj.measurable.comp (measurable_complexEnergy_fastPoint mol _)

/-- **The energy at distant positions.** Here `r` is the common radius of the fast electrons, `s` is
the distance of electron `j`, and `R` is a bound of the positions of the nuclei. -/
lemma norm_complexEnergy_add_le (mol : Molecule) {c r s R : ℝ} {κ : ℂ} (hκ : 1 ≤ ‖κ‖)
    (hR : ∀ b, ‖mol.position b‖ ≤ R) (hR0 : 0 ≤ R) (hcr : 0 < c * r) (hs : 0 < s)
    (h1 : 4 * R ≤ c * r) (h2 : 4 * s ≤ c * r) (h3 : 2 * R ≤ s) {x : Config n}
    (hxj : ‖pos x j‖ = s) (hx : ∀ i, i ≠ j → c * r ≤ ‖pos x i‖ ∧
      ∀ k, k ≠ j → k ≠ i → c * r ≤ ‖pos x i - pos x k‖) :
    ‖mol.complexEnergy (fastPoint j κ x) + (mol.totalCharge / s : ℝ)‖ ≤
      n * mol.totalCharge * (2 / (c * r) + 2 * R / s ^ 2) + n * n * (2 / (c * r)) := by
  have hq : 0 ≤ 2 * R / s ^ 2 := by positivity
  have hq' : 0 ≤ 2 / (c * r) := by positivity
  -- an electron with a large position and a point at the distance `s` or less
  have hfar : ∀ i, i ≠ j → ∀ y : R3, 4 * ‖y‖ ≤ c * r →
      ‖complexInverseDistance (fun k => κ * pos x i k) fun k => 1 * y k‖ ≤ 2 / (c * r) := by
    intro i hi y hy
    have h4 : c * r ≤ ‖κ‖ * ‖pos x i‖ := by nlinarith [(hx i hi).1, norm_nonneg (pos x i)]
    refine (norm_complexInverseDistance_mul_le (hcr.trans_le h4) ?_).trans (by gcongr)
    rw [norm_one, one_mul]
    exact hy.trans h4
  have hnuc : ∀ i b, ‖complexInverseDistance (fun k => (if i = j then 1 else κ) * pos x i k)
      (fun k => 1 * mol.position b k) - (if i = j then (1 / s : ℝ) else 0 : ℝ)‖ ≤
        2 / (c * r) + 2 * R / s ^ 2 := by
    intro i b
    by_cases hi : i = j
    · subst hi
      simp only [ite_true, one_mul]
      rw [complexInverseDistance_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      set d := dist (pos x i) (mol.position b) with hd
      have e1 : |s - d| ≤ R := by
        have h4 := abs_norm_sub_norm_le (pos x i) (pos x i - mol.position b)
        rw [sub_sub_cancel, hxj, ← dist_eq_norm] at h4
        exact h4.trans (hR b)
      have e2 : s / 2 ≤ d := by linarith [(abs_le.1 e1).2]
      have hd0 : 0 < d := by linarith
      have e3 : 1 / d - 1 / s = (s - d) / (d * s) := by field_simp
      rw [e3, abs_div, abs_of_pos (by positivity : 0 < d * s)]
      calc |s - d| / (d * s) ≤ R / (s / 2 * s) := by gcongr
        _ = 2 * R / s ^ 2 := by field_simp
        _ ≤ _ := le_add_of_nonneg_left hq'
    · simp only [hi, ite_false, Complex.ofReal_zero, sub_zero]
      exact (hfar i hi _ (by linarith [hR b])).trans (le_add_of_nonneg_right hq)
  have hpair : ∀ i l, ‖(if i < l then complexInverseDistance
      (fun k => (if i = j then 1 else κ) * pos x i k)
        fun k => (if l = j then 1 else κ) * pos x l k else 0)‖ ≤ 2 / (c * r) := by
    intro i l
    by_cases hil : i < l
    swap
    · rwa [ite_eq_right hil, norm_zero]
    rw [ite_eq_left hil]
    by_cases hi : i = j
    · have hl : l ≠ j := fun h => hil.ne (hi.trans h.symm)
      rw [complexInverseDistance_comm]
      simp only [hi, hl, ite_true, ite_false]
      exact hfar l hl _ (by rwa [hxj])
    by_cases hl : l = j
    · simp only [hi, hl, ite_true, ite_false]
      exact hfar i hi _ (by rwa [hxj])
    simp only [hi, hl, ite_false]
    have h4 := (hx i hi).2 l hl hil.ne'
    refine (norm_complexInverseDistance_le hcr ?_).trans (by gcongr; norm_num)
    have h5 : ∑ k, (κ * pos x i k - κ * pos x l k) ^ 2 =
        κ ^ 2 * ((‖pos x i - pos x l‖ ^ 2 : ℝ) : ℂ) := by
      simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Fin.sum_univ_three]
      push_cast
      ring
    rw [h5, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    refine pow_le_pow_left₀ hcr.le ?_ 2
    nlinarith [norm_nonneg (pos x i - pos x l)]
  have hsum : mol.complexEnergy (fastPoint j κ x) + (mol.totalCharge / s : ℝ) =
      -(∑ i, ∑ b, mol.charge b * (complexInverseDistance
          (fun k => (if i = j then 1 else κ) * pos x i k) (fun k => 1 * mol.position b k) -
            (if i = j then (1 / s : ℝ) else 0 : ℝ))) +
        ∑ i, ∑ l, if i < l then complexInverseDistance
          (fun k => (if i = j then 1 else κ) * pos x i k)
            fun k => (if l = j then 1 else κ) * pos x l k else 0 := by
    have h4 : ∑ i, ∑ b, (mol.charge b : ℂ) * ((if i = j then (1 / s : ℝ) else 0 : ℝ) : ℂ) =
        (mol.totalCharge / s : ℝ) := by
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp only [ite_true, ← Finset.sum_mul, Molecule.totalCharge]
      push_cast
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, h4, complexEnergy_fastPoint]
    ring
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    calc _ ≤ ∑ _i : Fin n, ∑ b, mol.charge b * (2 / (c * r) + 2 * R / s ^ 2) := by
          refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun b _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mol.charge_pos b).le]
          exact mul_le_mul_of_nonneg_left (hnuc i b) (mol.charge_pos b).le
      _ = _ := by
          rw [Finset.sum_const, ← Finset.sum_mul, Molecule.totalCharge, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  · calc _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, 2 / (c * r) :=
          norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun l _ => hpair i l
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **The energy in the region.** -/
theorem exists_fastEnergy_bound (mol : Molecule) (j : Fin n) {c : ℝ} (hc : 0 < c) :
    ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∀ t, ∀ x ∈ fastRegion j c C t,
      ‖fastEnergy mol j t x + (mol.totalCharge / ‖pos x j‖ : ℝ)‖ ≤
        C * (1 / ‖others j x‖ + 1 / ‖pos x j‖ ^ 2) := by
  set R : ℝ := ∑ b, ‖mol.position b‖ with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZ : 0 ≤ mol.totalCharge := Finset.sum_nonneg fun b _ => (mol.charge_pos b).le
  have hRb : ∀ b, ‖mol.position b‖ ≤ R := fun b =>
    Finset.single_le_sum (f := fun b => ‖mol.position b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)
  set B := n * mol.totalCharge * (2 / c + 2 * R) + n * n * (2 / c) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 + B + 4 / c + 2 * R, by linarith [div_pos four_pos hc], fun C hC t x hx => ?_⟩
  have h4c := div_pos four_pos hc
  obtain ⟨h1, h2, h3, h4⟩ := hx
  set r := ‖others j x‖ with hr
  set s := ‖pos x j‖ with hs
  have hs0 : 0 < s := by linarith
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < r := lt_trans (by positivity) h2
  have h5 : 4 * s ≤ c * r := by
    have h6 : 4 / c * s ≤ r := (mul_le_mul_of_nonneg_right (by linarith) hs0.le).trans h2.le
    calc 4 * s = c * (4 / c * s) := by field_simp
      _ ≤ c * r := by gcongr
  have h6 : 2 * R ≤ s := by linarith
  have key : ∀ κ : ℂ, 1 ≤ ‖κ‖ →
      ‖mol.complexEnergy (fastPoint j κ x) + (mol.totalCharge / s : ℝ)‖ ≤
        C * (1 / r + 1 / s ^ 2) := fun κ hκ => by
    refine (norm_complexEnergy_add_le mol hκ hRb hR0 (mul_pos hc hr0) hs0 (by linarith) h5 h6
      hs.symm fun i hi => ⟨(h4 i hi).1.le, fun k hk hki => ((h4 i hi).2 k hk hki).le⟩).trans ?_
    calc _ = n * mol.totalCharge * (2 / c * (1 / r) + 2 * R * (1 / s ^ 2)) +
          n * n * (2 / c * (1 / r)) := by field_simp
      _ ≤ n * mol.totalCharge * ((2 / c + 2 * R) * (1 / r + 1 / s ^ 2)) +
          n * n * (2 / c * (1 / r + 1 / s ^ 2)) := by
          have e1 : 0 ≤ 1 / r := by positivity
          have e2 : 0 ≤ 1 / s ^ 2 := by positivity
          have e3 : 0 ≤ 2 / c := by positivity
          gcongr
          · nlinarith [mul_nonneg hR0 e1, mul_nonneg e3 e2]
          · linarith
      _ = B * (1 / r + 1 / s ^ 2) := by rw [hB]; ring
      _ ≤ _ := by gcongr; linarith
  have hone : ∀ t : ℝ, 1 ≤ ‖(1 : ℂ) + t * Complex.I‖ := fun t => by
    have h7 := Complex.abs_re_le_norm (1 + t * Complex.I)
    simpa using h7
  unfold fastEnergy
  split_ifs with ht
  · refine key _ ?_
    simpa [sub_eq_add_neg] using hone (-t)
  · have h7 := key _ (hone t)
    rwa [← Complex.norm_conj, map_add, Complex.conj_ofReal] at h7

end MolecularGround
