module

public import MolecularGround.Analysis.PoleRemoval
public import MolecularGround.Analysis.StateSpace
public import MolecularGround.Analysis.FarResidual

/-!
# Solutions near one position of an electron

A function `f` of the configuration is ball bounded for electron `j` if the integral of `|f|` over
the configurations with this electron in the ball of radius `r` around `c` is at most `B r³`, with
one `B` for all `c` and `r` (`IsBallBounded`).

Let `Δu = 2 (W - E) u` with the Coulomb energy `W` of `n` electrons. Then `|u|² + |∇u|²` is ball
bounded (`HasH2Laplacian.isBallBounded`). The same holds for `(W + V(x_j)) |u|²`, where the
attraction of electron `j` to the nuclei is taken out of the energy
(`HasH2Laplacian.isBallBounded_restEnergy`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {mol : Molecule} {E : ℝ} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {u : Config n → F} {g : Fin n × Fin 3 → Config n → F}

/-- An electron and a nucleus, or two electrons. -/
abbrev Pole (mol : Molecule) (n : ℕ) :=
  (Fin n × Fin mol.numNuclei) ⊕ {p : Fin n × Fin n // p.1 < p.2}

namespace Pole

/-- The relative position as a linear map. -/
def map : Pole mol n → Config n →L[ℝ] R3
  | .inl p => posL p.1
  | .inr p => posL p.1.1 - posL p.1.2

/-- The point at which the pole is. -/
def center : Pole mol n → R3
  | .inl p => mol.position p.2
  | .inr _ => 0

/-- Coordinates that move the relative position. -/
def coordinates : Pole mol n → Fin 3 → Fin n × Fin 3
  | .inl p => fun a => (p.1, a)
  | .inr p => fun a => (p.1.1, a)

/-- The rate at which the coordinates move the relative position. -/
def rate : Pole mol n → ℝ
  | .inl _ => 1
  | .inr _ => 2

/-- The coefficient of the factor that removes the pole. -/
def coefficient : Pole mol n → ℝ
  | .inl p => mol.charge p.2
  | .inr _ => -(1 / 2)

lemma isRelative : ∀ p : Pole mol n, IsRelative p.map p.coordinates
  | .inl p => isRelative_posL p.1
  | .inr p => isRelative_sub p.2.ne

lemma hasRate : ∀ p : Pole mol n, HasRate p.map p.rate
  | .inl p => hasRate_posL p.1
  | .inr p => hasRate_sub p.2.ne

lemma coefficient_gt : ∀ p : Pole mol n, -1 < p.coefficient
  | .inl p => (neg_one_lt_zero).trans (mol.charge_pos p.2)
  | .inr _ => by norm_num [coefficient]

/-- The Coulomb energy as a sum over the poles. -/
lemma sum_eq (x : Config n) : ∑ p : Pole mol n, 2 * p.coefficient * p.rate *
    ‖p.map x - p.center‖⁻¹ = -(2 * mol.coulombEnergy x) := by
  have h1 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, ‖pos x p.1.1 - pos x p.1.2‖⁻¹ =
      ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter,
      ← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
        fun p => ‖pos x p.1 - pos x p.2‖⁻¹]
    simp only [dist_eq_norm, one_div]
  rw [Fintype.sum_sum_type, Molecule.coulombEnergy, ← h1, Fintype.sum_prod_type]
  simp only [map, center, rate, coefficient, posL_apply, Molecule.potential, dist_eq_norm,
    sub_apply, sub_zero, div_eq_mul_inv, mul_one, mul_assoc, ← Finset.mul_sum]
  ring

end Pole

/-- The integral of `|f|` over the configurations with electron `j` in a ball of radius `r` is at
most `B r³`. -/
structure IsBallBounded (j : Fin n) (f : Config n → ℝ) : Prop where
  integrable : Integrable f
  bound : ∃ B, ∀ (c : R3) (r : ℝ), 0 < r → ∫ x in {x | ‖pos x j - c‖ < r}, |f x| ≤ B * r ^ 3

namespace IsBallBounded

variable {j : Fin n} {f f' : Config n → ℝ}

lemma of_nonneg (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ (c : R3) (r : ℝ), 0 < r → ∫ x in {x | ‖pos x j - c‖ < r}, f x ≤ B * r ^ 3) :
    IsBallBounded j f :=
  ⟨hf, B, by simpa only [abs_of_nonneg (h0 _)] using hB⟩

lemma mono (hf : IsBallBounded j f) (hm : AEStronglyMeasurable f' volume)
    (h : ∀ᵐ x, |f' x| ≤ f x) : IsBallBounded j f' := by
  have h1 : Integrable f' := hf.integrable.mono' hm h
  obtain ⟨B, hB⟩ := hf.bound
  refine ⟨h1, B, fun c r hr => le_trans ?_ (hB c r hr)⟩
  exact setIntegral_mono_ae h1.abs.integrableOn hf.integrable.abs.integrableOn
    (h.mono fun x hx => hx.trans (le_abs_self _))

lemma const_mul (hf : IsBallBounded j f) (a : ℝ) : IsBallBounded j fun x => a * f x := by
  obtain ⟨B, hB⟩ := hf.bound
  refine ⟨hf.integrable.const_mul a, |a| * B, fun c r hr => ?_⟩
  simp only [abs_mul]
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB c r hr) (abs_nonneg _)

lemma add (hf : IsBallBounded j f) (hf' : IsBallBounded j f') :
    IsBallBounded j fun x => f x + f' x := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨B', hB'⟩ := hf'.bound
  refine ⟨hf.integrable.add hf'.integrable, B + B', fun c r hr => ?_⟩
  refine (setIntegral_mono (hf.integrable.add hf'.integrable).abs.integrableOn
    (hf.integrable.abs.add hf'.integrable.abs).integrableOn fun x => abs_add_le _ _).trans ?_
  rw [add_mul]
  exact (integral_add hf.integrable.abs.integrableOn hf'.integrable.abs.integrableOn).trans_le
    (add_le_add (hB c r hr) (hB' c r hr))

lemma zero : IsBallBounded j fun _ => 0 := ⟨integrable_zero _ _ _, 0, by simp⟩

lemma sum {κ : Type*} (s : Finset κ) {f : κ → Config n → ℝ}
    (hf : ∀ k ∈ s, IsBallBounded j (f k)) : IsBallBounded j fun x => ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end IsBallBounded

/-- **The gradient of a solution near one position.** -/
theorem HasH2Laplacian.isBallBounded
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) (j : Fin n) :
    IsBallBounded j fun x => ‖u x‖ ^ 2 + ∑ q, ‖g q x‖ ^ 2 := by
  obtain ⟨w, dw, lw, C, hw, hlw, huw⟩ := h.exists_remove_poles (P := Pole mol n) Pole.isRelative
    Pole.hasRate Pole.center Pole.coefficient_gt Finset.univ (C := |2 * E|) (ae_of_all _ fun x => by
      rw [Pole.sum_eq, ← add_smul]
      have e1 : 2 * (mol.coulombEnergy x - E) + -(2 * mol.coulombEnergy x) = -(2 * E) := by ring
      rw [e1, norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
  obtain ⟨B, -, hB⟩ := hw.exists_integral_ball_gradient_le hlw (isRelative_posL j)
    (hasRate_posL j) one_pos
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ)
  set K := C ^ 2 * (N + 1)
  have i0 := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have i1 := fun q => (h.hasH1Gradient.memLp_gradient q).integrable_norm_pow two_ne_zero
  have j0 := hw.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have j1 := fun q => (hw.hasH1Gradient.memLp_gradient q).integrable_norm_pow two_ne_zero
  have hK : 0 ≤ K := by positivity
  refine .of_nonneg (B := K * B) (i0.add (integrable_finsetSum _ fun q _ => i1 q))
    (fun x => by positivity) fun c r hr => ?_
  calc _ ≤ ∫ x in {x | ‖pos x j - c‖ < r}, K * (‖w x‖ ^ 2 + ∑ q, ‖dw q x‖ ^ 2) := by
        refine setIntegral_mono_ae (i0.add (integrable_finsetSum _ fun q _ => i1 q)).integrableOn
          ((j0.add (integrable_finsetSum _ fun q _ => j1 q)).const_mul K).integrableOn ?_
        filter_upwards [huw] with x hx
        have e1 : ‖u x‖ ^ 2 + ∑ q, ‖g q x‖ ^ 2 ≤ (‖u x‖ + ∑ q, ‖g q x‖) ^ 2 := by
          have e2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun q => ‖g q x‖)
            fun q _ => norm_nonneg _
          have e3 : 0 ≤ ‖u x‖ * ∑ q, ‖g q x‖ := by positivity
          nlinarith
        calc _ ≤ (‖u x‖ + ∑ q, ‖g q x‖) ^ 2 := e1
          _ ≤ (C * (‖w x‖ + ∑ q, ‖dw q x‖)) ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
          _ = C ^ 2 * (‖w x‖ + ∑ q, ‖dw q x‖) ^ 2 := by ring
          _ ≤ C ^ 2 * ((N + 1) * (‖w x‖ ^ 2 + ∑ q, ‖dw q x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (sq_add_sum_le _ _) (sq_nonneg _)
          _ = _ := by ring
    _ = K * ∫ x in {x | ‖pos x j - c‖ < r}, (‖w x‖ ^ 2 + ∑ q, ‖dw q x‖ ^ 2) :=
        integral_const_mul _ _
    _ ≤ K * (B * r ^ 3) := mul_le_mul_of_nonneg_left (hB c r hr) hK
    _ = _ := by ring

lemma IsTest.isBoundedSmooth_comp_pos {η : R3 → ℝ} (hη : IsTest η) (j : Fin n) :
    IsBoundedSmooth fun x : Config n => η (pos x j) := by
  choose C hC using fun a =>
    (hη.partialDeriv a).compact.exists_bound_of_continuous (hη.partialDeriv a).smooth.continuous
  obtain ⟨C₀, hC₀⟩ := hη.compact.exists_bound_of_continuous hη.smooth.continuous
  refine ⟨hη.smooth.comp (posL j).contDiff, ⟨C₀, fun x => hC₀ _⟩, ⟨∑ a, |C a|, fun q x => ?_⟩⟩
  rw [partialDeriv_comp_pos hη.smooth]
  split_ifs
  · exact ((hC _ _).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q.2))
  · rw [abs_zero]
    positivity

/-- A smooth cutoff in the position of one electron. -/
lemma exists_position_cutoff (c : R3) {r : ℝ} (hr : 0 < r) :
    ∃ b : R3 → ℝ, IsTest b ∧ (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧
      (∀ y, ‖y - c‖ < r → b y = 1) ∧ ∀ y, b y ≠ 0 → ‖y - c‖ < 2 * r := by
  let b : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, fun y => ⟨b.nonneg, b.le_one⟩, fun y hy => ?_,
    fun y hy => ?_⟩
  · exact b.one_of_mem_closedBall (mem_closedBall_iff_norm.2 hy.le)
  · have h1 : y ∈ Function.support b := hy
    rw [b.support_eq] at h1
    exact mem_ball_iff_norm.1 h1

/-- Hardy's inequality near one position, for the distances of the other electrons. -/
theorem HasH2Laplacian.isBallBounded_inv
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) {j k : Fin n}
    (hkj : k ≠ j) {ℓ : Config n →L[ℝ] R3} (hℓ : IsRelative ℓ fun a => (k, a)) (d : R3) :
    IsBallBounded j fun x => (‖ℓ x - d‖⁻¹ * ‖u x‖) ^ 2 := by
  obtain ⟨B, hball⟩ := (h.isBallBounded j).bound
  have hH := h.hasH1Gradient
  have i0 := hH.memLp.integrable_norm_pow two_ne_zero
  have i1 := fun q => (hH.memLp_gradient q).integrable_norm_pow two_ne_zero
  have e0 : ∀ x, (‖ℓ x - d‖⁻¹ * ‖u x‖) ^ 2 = ‖‖ℓ x - d‖⁻¹ • u x‖ ^ 2 := fun x => by
    rw [norm_smul, norm_inv, norm_norm]
  simp only [e0]
  refine .of_nonneg (B := 4 * (B * 8)) ((hH.hardy hℓ d).1.integrable_norm_pow two_ne_zero)
    (fun x => sq_nonneg _) fun c r hr => ?_
  obtain ⟨b, hb, hb01, hb1, hb2⟩ := exists_position_cutoff c hr
  have h1 := hH.mul (hb.isBoundedSmooth_comp_pos j)
  obtain ⟨m1, h2⟩ := h1.hardy hℓ d
  have hms : ∀ s, MeasurableSet {x : Config n | ‖pos x j - c‖ < s} := fun s =>
    measurableSet_lt ((continuous_pos j).sub continuous_const).norm.measurable measurable_const
  calc _ = ∫ x in {x | ‖pos x j - c‖ < r}, ‖‖ℓ x - d‖⁻¹ • b (pos x j) • u x‖ ^ 2 := by
        refine setIntegral_congr_fun (hms r) fun x hx => ?_
        simp only [hb1 _ hx, one_smul]
    _ ≤ ∫ x, ‖‖ℓ x - d‖⁻¹ • b (pos x j) • u x‖ ^ 2 :=
        setIntegral_le_integral (m1.integrable_norm_pow two_ne_zero)
          (ae_of_all _ fun x => sq_nonneg _)
    _ ≤ 4 * ∑ a, ∫ x, ‖mulGradient (fun x => b (pos x j)) u g (k, a) x‖ ^ 2 := h2
    _ ≤ 4 * (B * (2 * r) ^ 3) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hball c (2 * r) (by positivity)))
          (by norm_num)
        have i2 := fun a => (h1.memLp_gradient (k, a)).integrable_norm_pow two_ne_zero
        rw [← integral_finsetSum _ fun a _ => i2 a, ← integral_indicator (hms _)]
        refine integral_mono (integrable_finsetSum _ fun a _ => i2 a)
          ((i0.add (integrable_finsetSum _ fun q _ => i1 q)).abs.indicator (hms _)) fun x => ?_
        have e1 : ∀ a, ‖mulGradient (fun x => b (pos x j)) u g (k, a) x‖ ^ 2 =
            b (pos x j) ^ 2 * ‖g (k, a) x‖ ^ 2 := fun a => by
          have h3 := congrFun (partialDeriv_comp_pos hb.smooth j (k, a)) x
          simp only [hkj, ite_false] at h3
          rw [mulGradient, h3, zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        simp only [e1]
        by_cases hx : ‖pos x j - c‖ < 2 * r
        · rw [Set.indicator_of_mem (show x ∈ {x | ‖pos x j - c‖ < 2 * r} from hx)]
          have e2 : ∑ a, ‖g (k, a) x‖ ^ 2 ≤ ∑ q, ‖g q x‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            exact Finset.single_le_sum (f := fun k => ∑ a, ‖g (k, a) x‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ k)
          have e3 : b (pos x j) ^ 2 ≤ 1 := pow_le_one₀ (hb01 _).1 (hb01 _).2
          rw [← Finset.mul_sum]
          refine (mul_le_of_le_one_left (by positivity) e3).trans (e2.trans ?_)
          exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_abs_self _)
        · rw [Set.indicator_of_notMem (show x ∉ {x | ‖pos x j - c‖ < 2 * r} from hx)]
          have e4 : b (pos x j) = 0 := by_contra fun h => hx (hb2 _ h)
          simp [e4]
    _ = _ := by ring

/-- The Coulomb energy without the attraction of electron `j` to the nuclei. -/
def Molecule.restEnergy (mol : Molecule) (j : Fin n) (x : Config n) : ℝ :=
  mol.coulombEnergy x + mol.potential (pos x j)

lemma abs_restEnergy_le (mol : Molecule) (j : Fin n) (x : Config n) :
    |mol.restEnergy j x| ≤ (∑ k ∈ Finset.univ.erase j, ∑ a,
      mol.charge a * ‖pos x k - mol.position a‖⁻¹) +
        ∑ k, ∑ l, if k < l then ‖pos x k - pos x l‖⁻¹ else 0 := by
  have h1 : mol.restEnergy j x = -(∑ k ∈ Finset.univ.erase j, ∑ a,
      mol.charge a * ‖pos x k - mol.position a‖⁻¹) +
        ∑ k, ∑ l, if k < l then ‖pos x k - pos x l‖⁻¹ else 0 := by
    rw [Molecule.restEnergy, Molecule.coulombEnergy,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Molecule.potential, dist_eq_norm, div_eq_mul_inv, one_mul]
    ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_of_nonneg]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mol.charge_pos a).le (by positivity)
  · rw [abs_of_nonneg]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

/-- **The energy without the attraction of one electron, near its position.** -/
theorem HasH2Laplacian.isBallBounded_restEnergy
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) (j : Fin n) :
    IsBallBounded j fun x => mol.restEnergy j x * ‖u x‖ ^ 2 := by
  have hH := h.hasH1Gradient
  have h0 : IsBallBounded j fun x => ‖u x‖ ^ 2 := by
    refine (h.isBallBounded j).mono (hH.memLp.aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : ∀ {k}, k ≠ j → ∀ {ℓ : Config n →L[ℝ] R3}, IsRelative ℓ (fun a => (k, a)) → ∀ d,
      IsBallBounded j fun x => ‖u x‖ ^ 2 + (‖ℓ x - d‖⁻¹ * ‖u x‖) ^ 2 := fun hk _ hℓ d =>
    h0.add (h.isBallBounded_inv hk hℓ d)
  have h2 := (IsBallBounded.sum (Finset.univ.erase j) fun k hk =>
    IsBallBounded.sum Finset.univ fun a _ => (h1 (Finset.ne_of_mem_erase hk) (isRelative_posL k)
      (mol.position a)).const_mul (mol.charge a)).add
    (IsBallBounded.sum Finset.univ fun k _ => IsBallBounded.sum Finset.univ fun l _ =>
      show IsBallBounded j fun x => if k < l then
        ‖u x‖ ^ 2 + (‖pos x k - pos x l‖⁻¹ * ‖u x‖) ^ 2 else 0 by
        by_cases hkl : k < l
        · simp only [hkl, ite_true]
          by_cases hk : k = j
          · have h3 := h1 (k := l) (fun hl => hkl.ne (hk.trans hl.symm)) (isRelative_sub hkl.ne') 0
            simpa only [sub_apply, posL_apply, sub_zero, norm_sub_rev] using h3
          · simpa only [sub_apply, posL_apply, sub_zero] using h1 hk (isRelative_sub hkl.ne) 0
        · simpa only [hkl, ite_false] using IsBallBounded.zero)
  have hm : AEStronglyMeasurable (fun x : Config n => mol.restEnergy j x) volume := by
    have h3 : Measurable mol.potential := by unfold Molecule.potential; fun_prop
    exact ((measurable_coulombEnergy mol).add
      (h3.comp (continuous_pos j).measurable)).aestronglyMeasurable
  refine h2.mono (hm.mul (hH.memLp.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun x => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u x‖)]
  have e1 : ∀ t : ℝ, t * ‖u x‖ ^ 2 ≤ ‖u x‖ ^ 2 + (t * ‖u x‖) ^ 2 := fun t => by
    nlinarith [mul_nonneg (sq_nonneg (t - 1)) (sq_nonneg ‖u x‖), sq_nonneg ((t - 1) * ‖u x‖),
      sq_nonneg (t * ‖u x‖), sq_nonneg ‖u x‖]
  refine (mul_le_mul_of_nonneg_right (abs_restEnergy_le mol j x) (sq_nonneg _)).trans ?_
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun k _ => ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (e1 _) (mol.charge_pos a).le
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs
    · exact e1 _
    · rw [zero_mul]

end MolecularGround
