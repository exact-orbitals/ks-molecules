module

public import MolecularGround.Analysis.PotentialExpansion
public import MolecularGround.Analysis.DerivativeEquation

/-!
# The potential of a molecule near the origin

Near the origin the potential is `Z / |y| + V`, where `Z` is the charge at the origin and `V` has an
expansion in monomials. Its derivative along `ζ` is `-Z ξ / |y|³ + S`. The coefficients of `η^b` and
`η^b t` in `S` are `c_b ∑ Zₐ |Rₐ|⁻¹ μₐ^{b+1}` and `(b + 1) c_{b+1} ∑ Zₐ |Rₐ|⁻¹ μₐ^{b+1} τₐ` with
`c_b > 0`, `μₐ = ξ(Rₐ) / |Rₐ|²` and `τₐ = 2 t(Rₐ) / |Rₐ|²`, where the sums are over the nuclei
`Rₐ ≠ 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {𝓕 : Frame} {r : ℝ}

/-- The nuclei that are not at the origin. -/
def Molecule.others (mol : Molecule) : Finset (Fin mol.numNuclei) :=
  {c | mol.position c ≠ 0}

/-- The charge at the origin. -/
def Molecule.originCharge (mol : Molecule) : ℝ := ∑ c with mol.position c = 0, mol.charge c

/-- The parts `V` of the potential and `S` of its derivative along `ζ` that come from the nuclei
away from the origin, and their expansions. -/
structure HasNucleusExpansion (mol : Molecule) (𝓕 : Frame) (r : ℝ) (V : R3 → ℝ)
    (v : ℕ → ℕ → ℕ → ℂ) (S : R3 → ℂ) (w : ℕ → ℕ → ℕ → ℂ) (c : ℕ → ℝ) : Prop where
  potential : ∀ y, ‖y‖ ≤ r → y ≠ 0 → mol.potential y = mol.originCharge / ‖y‖ + V y
  expansion : HasMonomialExpansion 𝓕 r V v
  slope : ∀ y, ‖y‖ ≤ r →
    potentialSlope 𝓕 mol y = -(mol.originCharge * (𝓕.ξ y * (‖y‖⁻¹ ^ 3 : ℝ))) + S y
  measurable : Measurable S
  bounded : ∃ B, ∀ y, ‖S y‖ ≤ B
  slope_expansion : HasExpansion 𝓕 r S w
  pos : ∀ b, 0 < c b
  coeff_zero : ∀ b, w 0 b 0 = c b * ∑ a ∈ mol.others, mol.charge a * ‖mol.position a‖⁻¹ *
    (𝓕.ξ (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ)) ^ (b + 1)
  coeff_one : ∀ b, w 0 b 1 = (b + 1) * c (b + 1) * ∑ a ∈ mol.others, mol.charge a *
    ‖mol.position a‖⁻¹ * (𝓕.ξ (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ)) ^ (b + 1) *
      (2 * 𝓕.t (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ))

/-- A sum over the nuclei, with the nucleus at the origin apart. -/
lemma Molecule.sum_eq (mol : Molecule) {M : Type*} [AddCommMonoid M]
    (f : Fin mol.numNuclei → M) :
    ∑ c, f c = ∑ c with mol.position c = 0, f c + ∑ c ∈ mol.others, f c :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- A ball around the origin that is far from the other nuclei. -/
lemma Molecule.exists_radius (mol : Molecule) :
    ∃ r > 0, ∀ c ∈ mol.others, 4 * r ≤ ‖mol.position c‖ := by
  rcases mol.others.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · refine ⟨(mol.others.inf' h fun c => ‖mol.position c‖) / 4, ?_, fun c hc => ?_⟩
    · refine div_pos ((Finset.lt_inf'_iff h).2 fun c hc => ?_) four_pos
      exact norm_pos_iff.2 (Finset.mem_filter.1 hc).2
    · rw [mul_div_cancel₀ _ four_ne_zero]
      exact Finset.inf'_le _ hc

lemma HasExpansion.indicator {f : R3 → ℂ} {v : ℕ → ℕ → ℕ → ℂ} (h : HasExpansion 𝓕 r f v) :
    HasExpansion 𝓕 r ((Metric.closedBall 0 r).indicator f) v :=
  h.congr fun y hy => (indicator_of_mem (by simpa using hy) f).symm

lemma HasExpansion.exists_bound {f : R3 → ℂ} {v : ℕ → ℕ → ℕ → ℂ} (h : HasExpansion 𝓕 r f v) :
    ∃ B, ∀ y, ‖(Metric.closedBall 0 r).indicator f y‖ ≤ B := by
  obtain ⟨C, hC, h⟩ := h 0
  refine ⟨C, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : R3) r
  · rw [indicator_of_mem hy]
    simpa using h y (by simpa using hy)
  · rwa [indicator_of_notMem hy, norm_zero]

/-- **The expansion near the origin exists.** -/
theorem Molecule.exists_nucleusExpansion (mol : Molecule) : ∃ r > 0, ∀ 𝓕 : Frame,
    ∃ V v S w c, HasNucleusExpansion mol 𝓕 r V v S w c := by
  obtain ⟨r, hr, hR⟩ := mol.exists_radius
  refine ⟨r, hr, fun 𝓕 => ?_⟩
  obtain ⟨c₁, -, -, hc₁⟩ := exists_binomial (1 / 2)
  obtain ⟨c₃, hc0, hcs, hc₃⟩ := exists_binomial (3 / 2)
  have h1 := HasExpansion.sum mol.others (fun c hc => hasExpansion_inv_pow (𝓕 := 𝓕) hr (hR c hc) 1
    (by simpa using hc₁) 1) fun c => (mol.charge c : ℂ)
  have h3 := HasExpansion.sum mol.others (fun c hc => hasExpansion_inv_pow (𝓕 := 𝓕) hr (hR c hc) 3
    (by simpa using hc₃) (MvPolynomial.C (𝓕.ξ (mol.position c)) - MvPolynomial.X 0))
      fun c => (mol.charge c : ℂ)
  set f : R3 → ℝ := fun y => ∑ c ∈ mol.others, mol.charge c * ‖y - mol.position c‖⁻¹ with hf
  obtain ⟨v, h1'⟩ : ∃ v, HasExpansion 𝓕 r (fun y => (f y : ℂ)) v := ⟨_, h1.congr fun y _ => by
    simp only [hf, map_one, one_mul, pow_one]
    push_cast; rfl⟩
  have hξ : Measurable 𝓕.ξ := by
    unfold Frame.ξ linearForm
    fun_prop
  have hpos : ∀ b, 0 < c₃ b := fun b => by
    induction b with
    | zero => rw [hc0]; exact one_pos
    | succ b ih =>
      have := hcs b
      have h4 : (0 : ℝ) < (b + 1) * c₃ (b + 1) := by rw [this]; positivity
      exact pos_of_mul_pos_right h4 (by positivity)
  refine ⟨(Metric.closedBall 0 r).indicator f, v, (Metric.closedBall 0 r).indicator _, _, c₃,
    ?_, ⟨hr, ?_, ?_, ?_⟩, ?_, ?_, h3.exists_bound, h3.indicator, hpos, ?_, ?_⟩
  · intro y hy _
    rw [indicator_of_mem (by simpa using hy), mol.potential_eq_inv, mol.sum_eq, hf,
      Molecule.originCharge, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(Finset.mem_filter.1 hc).2, sub_zero, div_eq_mul_inv]
  · exact (Finset.measurable_sum _ fun c _ => by fun_prop).indicator
      Metric.isClosed_closedBall.measurableSet
  · obtain ⟨B, hB⟩ := h1'.exists_bound
    refine ⟨B, fun y => le_trans (le_of_eq ?_) (hB y)⟩
    by_cases hy : y ∈ Metric.closedBall (0 : R3) r
    · rw [indicator_of_mem hy, indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, abs_zero, norm_zero]
  · exact h1'.congr fun y hy => by rw [indicator_of_mem (by simpa using hy)]
  · intro y hy
    rw [indicator_of_mem (by simpa using hy), potentialSlope, mol.sum_eq, neg_add]
    congr 1
    · rw [Molecule.originCharge, Complex.ofReal_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [(Finset.mem_filter.1 hc).2, sub_zero]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_sub, frameEval_C, (frameEval_X y).1, Frame.ξ, Frame.ξ, Frame.ξ, linearForm_sub]
      ring
  · refine Measurable.indicator (Finset.measurable_sum _ fun c _ => ?_)
      Metric.isClosed_closedBall.measurableSet
    simp only [map_sub, frameEval_C, (frameEval_X _).1]
    fun_prop
  · intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, coeff_X_zero_mul,
      (coeff_nucleusPolynomial_pow _ _ _).1, sub_zero, mul_ite, mul_zero, Finset.sum_ite_eq]
    rw [ite_eq_left (by simp)]
    push_cast
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, coeff_X_zero_mul,
      (coeff_nucleusPolynomial_pow _ _ _).2, sub_zero, mul_ite, mul_zero, Finset.sum_ite_eq]
    rw [ite_eq_left (by simp)]
    push_cast
    simp only [div_eq_mul_inv, ← inv_pow]
    ring

end MolecularGround
