module

public import MolecularGround.Analysis.CurveSlopes
public import MolecularGround.Analysis.Jets
public import MolecularGround.Analysis.WeightedEnergy

/-!
# The Coulomb energy on the curve

The sum `q` of all inverse distances satisfies Hardy's inequality
(`exists_isHardyWeight_nearness`). The Coulomb energy at the points of the curve is holomorphic in
the parameters, and it is at most a constant times `q` (`IsBend.complexEnergy`). At real points it
is the Coulomb energy (`complexEnergy_ofReal`).
-/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- The sum of the inverse distances between electrons and nuclei and between the electrons. -/
def Molecule.nearness (mol : Molecule) (x : Config n) : ℝ :=
  (∑ j, ∑ b, ‖pos x j - mol.position b‖⁻¹) +
    ∑ j, ∑ k, if j < k then ‖pos x j - pos x k‖⁻¹ else 0

lemma Molecule.nearness_nonneg (mol : Molecule) (x : Config n) : 0 ≤ mol.nearness x := by
  refine add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ => by positivity)
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
  split_ifs <;> positivity

lemma measurable_nearness (mol : Molecule) : Measurable (mol.nearness : Config n → ℝ) := by
  have h : ∀ j, Continuous fun x : Config n => pos x j := fun j => (posL j).continuous
  unfold Molecule.nearness
  refine Measurable.add (Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun b _ =>
    ((h j).sub continuous_const).norm.measurable.inv) (Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun k _ => ?_)
  split_ifs
  · exact ((h j).sub (h k)).norm.measurable.inv
  · exact measurable_const

/-- **Hardy's inequality** for the sum of the inverse distances. -/
lemma exists_isHardyWeight_nearness (mol : Molecule) (n : ℕ) :
    ∃ C, IsHardyWeight (mol.nearness : Config n → ℝ) C := by
  let κ := (Fin n × Fin mol.numNuclei) ⊕ (Fin n × Fin n)
  refine ⟨Fintype.card κ * ∑ _k : κ, 4, by positivity, fun w g h => ?_⟩
  let T : κ → Config n → ℂ := Sum.elim (fun p x => ‖pos x p.1 - mol.position p.2‖⁻¹ • w x)
    fun p x => (if p.1 < p.2 then ‖pos x p.1 - pos x p.2‖⁻¹ else 0) • w x
  have h1 : ∀ k, MemLp (T k) 2 volume ∧ ∫ x, ‖T k x‖ ^ 2 ≤ 4 * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
    rintro (⟨j, a⟩ | ⟨j, k⟩)
    · exact h.hardy_nucleus j (mol.position a)
    · by_cases hjk : j < k
      · obtain ⟨h2, h3⟩ := h.hardy (isRelative_sub hjk.ne) 0
        simp only [sub_zero, sub_apply, posL_apply] at h2 h3
        refine ⟨by simpa [T, hjk] using h2, ?_⟩
        simp only [T, Sum.elim_inr, hjk, ite_true]
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j => ∑ a, ∫ x, ‖g (j, a) x‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ j)
      · refine ⟨by simp [T, hjk], ?_⟩
        simp only [T, Sum.elim_inr, hjk, ite_false, zero_smul, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
        positivity
  have h2 : ∀ x, mol.nearness x • w x = ∑ k, T k x := by
    intro x
    simp only [T, κ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      Molecule.nearness, add_smul, Finset.sum_smul]
  simp only [h2]
  refine ⟨memLp_finsetSum _ fun k _ => (h1 k).1,
    (integral_sq_norm_sum_le fun k => (h1 k).1).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (h1 k).2) (Nat.cast_nonneg _)

/-- The distance of two points of `ℝ³` in coordinates. -/
lemma norm_sub_eq_sqrt (a b : R3) : ‖a - b‖ = √(∑ k, (a k - b k) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

lemma complexInverseDistance_ofReal (a b : R3) :
    complexInverseDistance (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) = (1 / dist a b : ℝ) := by
  have h1 : ∑ k, ((a k : ℂ) - b k) ^ 2 = ((∑ k, (a k - b k) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (0 : ℝ) ≤ ∑ k, (a k - b k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [complexInverseDistance, h1, dist_eq_norm, norm_sub_eq_sqrt,
    show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow h2,
    Real.rpow_neg h2, ← Real.sqrt_eq_rpow, one_div]

/-- At real points this is the Coulomb energy. -/
lemma complexEnergy_ofReal (mol : Molecule) (x : Config n) :
    mol.complexEnergy (fun p => (x p : ℂ)) = mol.coulombEnergy x := by
  have h1 : ∀ j b, complexInverseDistance (fun k => (x (j, k) : ℂ))
      (fun k => (mol.position b k : ℂ)) = (1 / dist (pos x j) (mol.position b) : ℝ) := fun j b =>
    complexInverseDistance_ofReal (pos x j) (mol.position b)
  have h2 : ∀ j k, complexInverseDistance (fun i => (x (j, i) : ℂ))
      (fun i => (x (k, i) : ℂ)) = (1 / dist (pos x j) (pos x k) : ℝ) := fun j k =>
    complexInverseDistance_ofReal (pos x j) (pos x k)
  rw [Molecule.complexEnergy, Molecule.coulombEnergy]
  simp only [h1, h2, Molecule.potential]
  push_cast
  refine congrArg₂ _
    (congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_))
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  · ring
  · split_ifs <;> simp

namespace IsBend

variable {C L Y T ρ r : ℝ} {a b : ℝ → ℝ} {w : ℂ × ℂ}

lemma bentPoint_eq (h : IsBend C L Y T ρ r a b) (w : ℂ × ℂ) {s : ℝ} (hs : |s| ≤ Y) :
    bentPoint a b w s = s := by
  rw [bentPoint, h.zero_left s hs, h.zero_right s hs]
  simp

/-- **The Coulomb energy on the curve.** -/
lemma complexEnergy (h : IsBend C L Y T ρ r a b) (mol : Molecule)
    (hY : ∀ b k, |mol.position b k| ≤ Y) (x : Config n) :
    DifferentiableOn ℂ (fun w => mol.complexEnergy fun p => bentPoint a b w (x p))
      (bendDomain T ρ r) ∧
    ∀ w ∈ bendDomain T ρ r, ‖mol.complexEnergy fun p => bentPoint a b w (x p)‖ ≤
      (1 + ∑ b, mol.charge b) * (2 * (1 + C * T)) * mol.nearness x := by
  have hκ : 0 ≤ C * T := mul_nonneg h.C_nonneg h.T_nonneg
  have h1 : ∀ w j c, complexInverseDistance (fun k => bentPoint a b w (x (j, k)))
      (fun k => (mol.position c k : ℂ)) = complexInverseDistance
        (fun k => bentPoint a b w (x (j, k))) fun k => bentPoint a b w (mol.position c k) :=
    fun w j c => by simp only [h.bentPoint_eq w (hY _ _)]
  have h2 : ∀ (j : Fin n) (c : Fin mol.numNuclei),
      √(∑ k, (x (j, k) - mol.position c k) ^ 2) = ‖pos x j - mol.position c‖ := fun j c =>
    (norm_sub_eq_sqrt (pos x j) _).symm
  have h3 : ∀ j k : Fin n, √(∑ i, (x (j, i) - x (k, i)) ^ 2) = ‖pos x j - pos x k‖ := fun j k =>
    (norm_sub_eq_sqrt (pos x j) (pos x k)).symm
  simp only [Molecule.complexEnergy, h1]
  refine ⟨?_, fun w hw => ?_⟩
  · refine DifferentiableOn.add (DifferentiableOn.neg (DifferentiableOn.fun_sum fun j _ =>
      DifferentiableOn.fun_sum fun c _ => (h.inverseDistance _ _).1.const_mul _))
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_sum fun k _ => ?_)
    split_ifs
    · exact (h.inverseDistance _ _).1
    · exact differentiableOn_const _
  · have hZ : 0 ≤ ∑ b, mol.charge b := Finset.sum_nonneg fun b _ => (mol.charge_pos b).le
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, Molecule.nearness, mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      have h4 := (h.inverseDistance (fun k => x (j, k)) (mol.position c)).2 w hw
      rw [h2] at h4
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mol.charge_pos c).le, mul_assoc]
      refine mul_le_mul ?_ h4 (norm_nonneg _) (by linarith)
      linarith [Finset.single_le_sum (fun b _ => (mol.charge_pos b).le) (Finset.mem_univ c)]
    · rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      split_ifs
      · have h4 := (h.inverseDistance (fun i => x (j, i)) fun i => x (k, i)).2 w hw
        rw [h3] at h4
        refine h4.trans ?_
        rw [mul_assoc (1 + _)]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      · simp

end IsBend

end MolecularGround
