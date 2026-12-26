module

public import MolecularGround.Analysis.WeightedInequality

/-!
# Exchange of electrons

Permutations of the electrons preserve the measure, and `∑_σ |Ψ_σ|²` is invariant under them. So the
repulsion of two electrons can be averaged over their exchange. In the weighted inequality for an
antisymmetric eigenvector only the force of the nuclei is left, if the average has the right sign
(`weighted_inequality_sum`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- A permutation of the electrons as a linear isometry. -/
def permuteL (π : Equiv.Perm (Fin n)) : Config n ≃ₗᵢ[ℝ] Config n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr π (Equiv.refl _)).symm

lemma permuteL_apply (π : Equiv.Perm (Fin n)) (x : Config n) : permuteL π x = permute π x := by
  ext p
  simp [permuteL, permute, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Prod.map]

lemma norm_permute (π : Equiv.Perm (Fin n)) (x : Config n) : ‖permute π x‖ = ‖x‖ := by
  rw [← permuteL_apply, LinearIsometryEquiv.norm_map]

lemma measurePreserving_permute (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (permute π : Config n → Config n) volume volume := by
  have h := (permuteL π).measurePreserving
  have e : ⇑(permuteL π) = permute π := funext (permuteL_apply π)
  rwa [e] at h

lemma pos_permute (π : Equiv.Perm (Fin n)) (x : Config n) (j : Fin n) :
    pos (permute π x) j = pos x (π j) := rfl

/-- The density `∑_σ |Ψ_σ|²` is invariant under permutations of the electrons. -/
lemma IsAntisymmetric.sum_norm_sq_permute {Ψ : Spins n → Config n → ℂ} (h : IsAntisymmetric Ψ)
    (π : Equiv.Perm (Fin n)) : ∀ᵐ x, ∑ σ, ‖Ψ σ (permute π x)‖ ^ 2 = ∑ σ, ‖Ψ σ x‖ ^ 2 := by
  filter_upwards [ae_all_iff.2 fun σ => h π σ] with x hx
  rw [← (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : Equiv.arrowCongr π.symm (Equiv.refl (Fin 2)) σ = σ ∘ π := by
    ext i
    simp [Equiv.arrowCongr]
  rw [h1, hx, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2 <;> simp [h2]

/-- `(xⱼ - xₖ) · (∇ⱼF - ∇ₖF)`, the rate at which the weight pushes two electrons apart. -/
def pairPush (F : Config n → ℝ) (j k : Fin n) (x : Config n) : ℝ :=
  ⟪pos x j - pos x k, pos (∇ F x) j - pos (∇ F x) k⟫_ℝ

/-- A radial field `a(y) y` whose length grows with `|y|` pushes two points apart. -/
lemma radial_inner_nonneg {y z : R3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ‖z‖ ≤ ‖y‖ → b * ‖z‖ ≤ a * ‖y‖) (h' : ‖y‖ ≤ ‖z‖ → a * ‖y‖ ≤ b * ‖z‖) :
    0 ≤ ⟪y - z, a • y - b • z⟫_ℝ := by
  have h1 : ⟪y - z, a • y - b • z⟫_ℝ = a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 - (a + b) * ⟪y, z⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm y z]
    ring
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm y z) (add_nonneg ha hb)
  have h3 : 0 ≤ (‖y‖ - ‖z‖) * (a * ‖y‖ - b * ‖z‖) := by
    rcases le_total ‖z‖ ‖y‖ with h4 | h4
    · exact mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (h h4))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h4) (sub_nonpos.2 (h' h4))
  rw [h1]
  nlinarith

variable {F : Config n → ℝ} {M : ℝ} {mol : Molecule} {E : ℝ} {Ψ : Spins n → Config n → ℂ}
  {g : Spins n → Fin n × Fin 3 → Config n → ℂ}

/-- The average of the repulsion over the exchange of the two electrons has a sign. -/
lemma sum_integral_pairForce_nonneg (hΨ : IsAntisymmetric Ψ) {j k : Fin n}
    (hi : ∀ σ, Integrable fun x => pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2)
    (hs : ∀ x, 0 ≤ Real.exp (F x) ^ 2 * pairPush F j k x +
      Real.exp (F (permute (Equiv.swap j k) x)) ^ 2 *
        pairPush F j k (permute (Equiv.swap j k) x)) :
    0 ≤ ∑ σ, ∫ x, pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 := by
  set T : Config n → Config n := permute (Equiv.swap j k) with hT
  rw [← integral_finsetSum _ fun σ _ => hi σ]
  set Q : Config n → ℝ := fun x => ∑ σ, pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 with hQ
  have hQi : Integrable Q := integrable_finsetSum _ fun σ _ => hi σ
  have hmp := measurePreserving_permute (Equiv.swap j k)
  have hQT : Integrable fun x => Q (T x) := hmp.integrable_comp_of_integrable hQi
  have h1 : ∫ x, Q (T x) = ∫ x, Q x := by
    have h2 := integral_map (f := Q) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hQi.aestronglyMeasurable)
    rw [hmp.map_eq] at h2
    exact h2.symm
  have h3 : 0 ≤ ∫ x, (Q x + Q (T x)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hΨ.sum_norm_sq_permute (Equiv.swap j k)] with x hx
    have e1 : ∀ x, Q x = (‖pos x j - pos x k‖ ^ 3)⁻¹ * (Real.exp (F x) ^ 2 * pairPush F j k x) *
        ∑ σ, ‖Ψ σ x‖ ^ 2 := by
      intro x
      simp only [hQ, pairForce, pairPush, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have e2 : ‖pos (T x) j - pos (T x) k‖ = ‖pos x j - pos x k‖ := by
      simp only [hT, pos_permute, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact norm_sub_rev _ _
    simp only [Pi.zero_apply]
    rw [e1, e1, e2, hx, ← add_mul, ← mul_add]
    exact mul_nonneg (mul_nonneg (by positivity) (hs x))
      (Finset.sum_nonneg fun σ _ => sq_nonneg _)
  rw [integral_add hQi hQT, h1] at h3
  linarith

/-- **Weighted inequality for an antisymmetric eigenvector.** If the average of the repulsion over
the exchange of two electrons has the right sign, only the force of the nuclei is left. -/
theorem weighted_inequality_sum (hD : WeightedIdentity) (hΨ : IsAntisymmetric Ψ)
    (h : ∀ σ, IsH2Solution mol E (Ψ σ) (g σ)) (hF : IsTameWeight F M)
    (hu : ∀ σ, MemLp (fun x => Real.exp (F x) • Ψ σ x) 2 volume)
    (hs : ∀ j k x, j ≠ k → 0 ≤ Real.exp (F x) ^ 2 * pairPush F j k x +
      Real.exp (F (permute (Equiv.swap j k) x)) ^ 2 *
        pairPush F j k (permute (Equiv.swap j k) x)) :
    ∑ σ, ((∫ x, hessianForm F x fun i => weightedGradient F (Ψ σ) (g σ) i x) +
      ∫ x, (weightPotential F x - nuclearForce mol F x) * ‖Real.exp (F x) • Ψ σ x‖ ^ 2) ≤ 0 := by
  have h1 := fun σ => weighted_inequality hD (h σ) hF (hu σ)
  have i1 : ∀ σ, ∀ j k : Fin n, Integrable fun x =>
      if j < k then pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 else 0 := by
    intro σ j k
    by_cases hjk : j < k
    · simpa [hjk] using hF.integrable_pairForce (h1 σ).1 hjk.ne
    · simp [hjk]
  have h2 : ∀ σ, ∫ x, weightedDensity mol F (Ψ σ) (g σ) x =
      ((∫ x, hessianForm F x fun i => weightedGradient F (Ψ σ) (g σ) i x) +
        ∫ x, (weightPotential F x - nuclearForce mol F x) * ‖Real.exp (F x) • Ψ σ x‖ ^ 2) +
      ∑ j, ∑ k, ∫ x, if j < k then pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 else 0 := by
    intro σ
    have i2 := hF.integrable_hessianForm (h1 σ).1.memLp_gradient
    have i3 : Integrable fun x => (weightPotential F x - nuclearForce mol F x) *
        ‖Real.exp (F x) • Ψ σ x‖ ^ 2 := by
      simp only [sub_mul]
      exact (hF.integrable_weightPotential (hu σ)).sub (hF.integrable_nuclearForce (h1 σ).1)
    have i4 : Integrable fun x => (hessianForm F x fun i => weightedGradient F (Ψ σ) (g σ) i x) +
        (weightPotential F x - nuclearForce mol F x) * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 := i2.add i3
    simp only [← integral_finsetSum _ fun k _ => i1 σ _ k]
    rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 σ j k,
      ← integral_add i2 i3, ← integral_add i4 (integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => i1 σ j k)]
    refine integral_congr_ae ?_
    filter_upwards [ae_fderiv_coulombEnergy mol F] with x hx
    have h3 : ∑ j, ∑ k, (if j < k then pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 else 0) =
        (∑ j, ∑ k, if j < k then pairForce F j k x else 0) * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [weightedDensity, hx, h3]
    ring
  have h4 : ∑ σ, ∫ x, weightedDensity mol F (Ψ σ) (g σ) x ≤ 0 :=
    Finset.sum_nonpos fun σ _ => (h1 σ).2
  have h5 : 0 ≤ ∑ σ, ∑ j, ∑ k,
      ∫ x, if j < k then pairForce F j k x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hjk : j < k
    · simpa [hjk] using sum_integral_pairForce_nonneg hΨ
        (fun σ => hF.integrable_pairForce (h1 σ).1 hjk.ne) fun x => hs j k x hjk.ne
    · simp [hjk]
  simp only [h2] at h4
  rw [Finset.sum_add_distrib] at h4
  linarith

end MolecularGround
