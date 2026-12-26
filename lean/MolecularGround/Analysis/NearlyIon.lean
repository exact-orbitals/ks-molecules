module

public import MolecularGround.Analysis.Slices

/-!
# From a state far away to the electrons that stay

A *far state* is a family of functions of all electrons that varies slowly with the electrons that
leave and nearly solves the equation of the electrons that stay. One of its averages over the
electrons that leave is then a *nearly bound ion*, a family of functions of the electrons that stay
with the same properties (`exists_nearlyIon`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

namespace Division

variable (e : Division n m q)

/-- The spins of the two groups of electrons, put together. -/
def joinSpin : Spins m × Spins q ≃ Spins n :=
  (Equiv.sumArrowEquivProdArrow (Fin m) (Fin q) (Fin 2)).symm.trans (e.arrowCongr (Equiv.refl _))

/-- A permutation of the electrons that stay. -/
def permStaying (π : Equiv.Perm (Fin q)) : Equiv.Perm (Fin n) :=
  e.permCongr (Equiv.sumCongr (Equiv.refl _) π)

lemma sign_permStaying (π : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (e.permStaying π) = Equiv.Perm.sign π := by
  rw [permStaying, Equiv.Perm.sign_permCongr]
  exact (Equiv.Perm.sign_sumCongr _ _).trans (by simp)

lemma permStaying_inl (π : Equiv.Perm (Fin q)) (i : Fin m) :
    e.permStaying π (e (.inl i)) = e (.inl i) := by
  simp [permStaying, Equiv.permCongr_apply]

lemma permStaying_inr (π : Equiv.Perm (Fin q)) (i : Fin q) :
    e.permStaying π (e (.inr i)) = e (.inr (π i)) := by
  simp [permStaying, Equiv.permCongr_apply]

lemma joinSpin_comp (τ : Spins m) (σ : Spins q) (π : Equiv.Perm (Fin q)) :
    e.joinSpin (τ, σ) ∘ e.permStaying π = e.joinSpin (τ, σ ∘ π) := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [joinSpin, permStaying_inl, permStaying_inr, Equiv.arrowCongr]

lemma permute_join (π : Equiv.Perm (Fin q)) (X : Config m) (y : Config q) :
    permute (e.permStaying π) (e.join X y) = e.join X (permute π y) := by
  ext ⟨j, a⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [permute, join, permStaying_inl, permStaying_inr]

/-- The function `-½ΔU + (W(y) - L) U`, where `W(y)` is the Coulomb energy of the electrons that
stay. -/
def residual (mol : Molecule) (L : ℝ) (U lU : Config n → ℂ) (x : Config n) : ℂ :=
  -(1 / 2 : ℝ) • lU x + (mol.coulombEnergy (e.staying x) - L) • U x

/-- A property that holds almost everywhere holds on almost all slices. -/
lemma ae_join {P : Config n → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ y, ∀ᵐ X, P (e.join X y) := by
  have h1 := e.measurePreserving_join.quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ p : Config q × Config m ∂(volume.prod volume), P (e.join p.2 p.1) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

section Average

variable {ζ : Config m → ℝ}

lemma ae_average_add (hζ : IsTest ζ) {u v : Config n → ℂ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) :
    ∀ᵐ y, e.average ζ (fun x => u x + v x) y = e.average ζ u y + e.average ζ v y := by
  filter_upwards [(e.memLp_average hζ hu).1, (e.memLp_average hζ hv).1] with y h1 h2
  simp only [average, smul_add]
  exact integral_add h1 h2

/-- The average nearly solves the equation of the electrons that stay. -/
lemma ae_shifted_average (hζ : IsTest ζ) {mol : Molecule} {L : ℝ} {U lU : Config n → ℂ}
    (hl : MemLp lU 2 volume) (hR : MemLp (e.residual mol L U lU) 2 volume) (v : Config q → ℂ) :
    ∀ᵐ y, mol.shifted L (e.average ζ U) (fun y => e.average ζ lU y + v y) y =
      e.average ζ (e.residual mol L U lU) y - (1 / 2 : ℝ) • v y := by
  filter_upwards [e.ae_average_add hζ hR (hl.const_smul (1 / 2 : ℝ))] with y h
  have h1 : (fun x => e.residual mol L U lU x + ((1 / 2 : ℝ) • lU) x) = fun x =>
      (mol.coulombEnergy (e.staying x) - L) • U x := by
    ext x
    simp only [residual, Pi.smul_apply]
    module
  have h2 : e.average ζ ((1 / 2 : ℝ) • lU) y = (1 / 2 : ℝ) • e.average ζ lU y :=
    e.average_smul_staying ζ (fun _ => (1 / 2 : ℝ)) lU y
  rw [h1, h2, e.average_smul_staying ζ (fun y => mol.coulombEnergy y - L)] at h
  simp only [Molecule.shifted, h]
  module

/-- The residual of an average. -/
lemma integral_sq_shifted_average_le (hζ : IsTest ζ) {mol : Molecule} {L : ℝ}
    {U lU : Config n → ℂ} (G : Fin n × Fin 3 → Config n → ℂ) (h : HasH2Laplacian U G lU)
    (hR : MemLp (e.residual mol L U lU) 2 volume) :
    ∫ y, ‖mol.shifted L (e.average ζ U) (fun y => e.average ζ lU y +
        ∑ p : Fin m × Fin 3, e.average (partialDeriv p ζ) (G (e (.inl p.1), p.2)) y) y‖ ^ 2 ≤
      2 * (∫ y, ‖e.average ζ (e.residual mol L U lU) y‖ ^ 2) +
        Fintype.card (Fin m × Fin 3) * ∑ p : Fin m × Fin 3,
          ∫ y, ‖e.average (partialDeriv p ζ) (G (e (.inl p.1), p.2)) y‖ ^ 2 := by
  have h1 : ∀ p : Fin m × Fin 3,
      MemLp (e.average (partialDeriv p ζ) (G (e (.inl p.1), p.2))) 2 volume := fun p =>
    (e.memLp_average (hζ.partialDeriv p) (h.hasH1Gradient.memLp_gradient _)).2.1
  have h2 := (e.memLp_average hζ hR).2.1
  have h3 := integral_sq_norm_sum_le h1
  have h4 := (h2.integrable_norm_pow two_ne_zero).const_mul 2
  have h5 := (memLp_finsetSum Finset.univ fun p _ => h1 p).integrable_norm_pow two_ne_zero
  refine le_trans ?_ (add_le_add_right h3 _)
  rw [← integral_const_mul, ← integral_add h4 h5]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (h4.add h5) ?_
  filter_upwards [e.ae_shifted_average hζ (mol := mol) (L := L) h.memLp_laplacian hR fun y =>
    ∑ p : Fin m × Fin 3, e.average (partialDeriv p ζ) (G (e (.inl p.1), p.2)) y] with y hy
  rw [hy]
  generalize e.average ζ (e.residual mol L U lU) y = A
  generalize ∑ p : Fin m × Fin 3, e.average (partialDeriv p ζ) (G (e (.inl p.1), p.2)) y = B
  have h6 := norm_sub_le A ((1 / 2 : ℝ) • B)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h6
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  change _ ≤ 2 * ‖A‖ ^ 2 + ‖B‖ ^ 2
  nlinarith [sq_nonneg (‖A‖ - 1 / 2 * ‖B‖), sq_nonneg ‖B‖]

end Average

end Division

/-- A family of functions of all electrons that varies slowly with the electrons that leave and
nearly solves the equation of the electrons that stay, with the energy `L`. It has a uniform
exponential weight in these electrons. Over bounded sets of positions of the electrons that leave,
it vanishes when one of the others is at a point of `Z`. -/
structure IsFarState (mol : Molecule) (e : Division n m q) (L β C ε : ℝ) (Z : Set R3)
    (U : Spins n → Config n → ℂ) (G : Spins n → Fin n × Fin 3 → Config n → ℂ)
    (lU : Spins n → Config n → ℂ) : Prop where
  memH2 : ∀ σ, HasH2Laplacian (U σ) (G σ) (lU σ)
  antisymmetric : ∀ (π : Equiv.Perm (Fin q)) (σ : Spins n), ∀ᵐ x,
    U (σ ∘ e.permStaying π) (permute (e.permStaying π) x) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * U σ x
  pos : 0 < ∑ σ, ∫ x, ‖U σ x‖ ^ 2
  memLp_weight : ∀ σ, MemLp (fun x => Real.exp (β * ‖e.staying x‖) • U σ x) 2 volume
  weight_le : ∑ σ, ∫ x, ‖Real.exp (β * ‖e.staying x‖) • U σ x‖ ^ 2 ≤ C * ∑ σ, ∫ x, ‖U σ x‖ ^ 2
  slow : ∑ σ, ∑ p : Fin m × Fin 3, ∫ x, ‖G σ (e (.inl p.1), p.2) x‖ ^ 2 ≤
    ε * ∑ σ, ∫ x, ‖U σ x‖ ^ 2
  memLp_residual : ∀ σ, MemLp (e.residual mol L (U σ) (lU σ)) 2 volume
  residual_le : ∑ σ, ∫ x, ‖e.residual mol L (U σ) (lU σ) x‖ ^ 2 ≤ ε * ∑ σ, ∫ x, ‖U σ x‖ ^ 2
  zero : ∀ p ∈ Z, ∀ σ j, ∀ ρ : ℝ,
    VanishesWhen (e (.inr j)) p ({x | ‖e.leaving x‖ < ρ}.indicator (U σ))

/-- An antisymmetric family of functions that nearly solves the equation `H_q w = L w`. -/
structure IsNearlyIon (mol : Molecule) (L β C ε : ℝ) (Z : Set R3)
    (w : Spins q → Config q → ℂ) (g : Spins q → Fin q × Fin 3 → Config q → ℂ)
    (l : Spins q → Config q → ℂ) : Prop where
  memH2 : ∀ σ, HasH2Laplacian (w σ) (g σ) (l σ)
  antisymmetric : IsAntisymmetric w
  pos : 0 < ∑ σ, ∫ y, ‖w σ y‖ ^ 2
  memLp_weight : ∀ σ, MemLp (fun y => Real.exp (β * ‖y‖) • w σ y) 2 volume
  weight_le : ∑ σ, ∫ y, ‖Real.exp (β * ‖y‖) • w σ y‖ ^ 2 ≤ C * ∑ σ, ∫ y, ‖w σ y‖ ^ 2
  residual_le : ∑ σ, ∫ y, ‖mol.shifted L (w σ) (l σ) y‖ ^ 2 ≤ ε * ∑ σ, ∫ y, ‖w σ y‖ ^ 2
  zero : ∀ p ∈ Z, VanishesAt p w

private lemma slice_algebra {C ε M C₁ S c A V R D : ℝ} (hC : 0 < C) (hε : 0 < ε) (hM : 0 < M)
    (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c * S) (hc0 : 0 ≤ c) (hε₀ : ε ≤ 1 / (2 * (C₁ + 1)))
    (h1 : M ≤ 2 * A + C₁ * (ε * M)) (h2 : V ≤ C * M) (h3 : R ≤ ε * M) (h4 : D ≤ S * (ε * M)) :
    0 < A - (16 * C)⁻¹ * V - (16 * (2 + c * S) * ε)⁻¹ * (2 * R + c * D) := by
  have h5 : C₁ * ε ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε₀
    nlinarith
  have h6 : (16 * C)⁻¹ * V ≤ M / 16 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h7 : (16 * (2 + c * S) * ε)⁻¹ * (2 * R + c * D) ≤ M / 16 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hc0]
  nlinarith [mul_le_mul_of_nonneg_right h5 hM.le]

private lemma slice_choice {a b A V R : ℝ} (ha : 0 < a) (hb : 0 < b) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (h : 0 < A - a⁻¹ * V - b⁻¹ * R) : 0 < A ∧ V ≤ a * A ∧ R ≤ b * A := by
  have h1 : 0 ≤ a⁻¹ * V := by positivity
  have h2 : 0 ≤ b⁻¹ * R := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · rw [← inv_mul_le_iff₀ ha]
    linarith
  · rw [← inv_mul_le_iff₀ hb]
    linarith

/-- A nonnegative test function with integral one. -/
lemma exists_isTest_integral_eq_one (ι : Type*) [Fintype ι] : ∃ ζ : EuclideanSpace ℝ ι → ℝ,
    IsTest ζ ∧ (∀ x, 0 ≤ ζ x) ∧ ∫ x, ζ x = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1, 2, by norm_num, by norm_num⟩
  exact ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed,
    b.integral_normed⟩

/-- **One slice.** Some average of a far state over the electrons that leave is a nearly bound ion.
-/
theorem exists_nearlyIon (e : Division n m q) : ∃ ε₀ > 0, ∃ K > 0,
    ∀ (mol : Molecule) (L β C ε : ℝ) (Z : Set R3) (U : Spins n → Config n → ℂ)
      (G : Spins n → Fin n × Fin 3 → Config n → ℂ) (lU : Spins n → Config n → ℂ),
      0 < C → 0 < ε → ε ≤ ε₀ → IsFarState mol e L β C ε Z U G lU →
      ∃ (w : Spins q → Config q → ℂ) (g : Spins q → Fin q × Fin 3 → Config q → ℂ)
        (l : Spins q → Config q → ℂ), IsNearlyIon mol L β (16 * C) (K * ε) Z w g l := by
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ := exists_isTest_integral_eq_one (Fin m × Fin 3)
  obtain ⟨C₁, hC₁, hlow⟩ := e.exists_le_integral_average hζ hζ1
  set c₂ : ℝ := 2 + Fintype.card (Fin m × Fin 3) *
    ∑ p : Fin m × Fin 3, (∫ X, |partialDeriv p ζ X|) ^ 2 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨1 / (2 * (C₁ + 1)), by positivity, 16 * c₂, by positivity,
    fun mol L β C ε Z U G lU hC hε hε₀ h => ?_⟩
  set M := ∑ σ, ∫ x, ‖U σ x‖ ^ 2 with hM
  have hM0 : 0 < M := h.pos
  let T : (Config m → ℝ) → (Config n → ℂ) → Config m → ℝ := fun ζ u a =>
    ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2
  let V : Spins n → Config n → ℂ := fun σ x => Real.exp (β * ‖e.staying x‖) • U σ x
  let φ : Spins n → Config m → ℝ := fun σ a => T ζ (U σ) a - (16 * C)⁻¹ * T ζ (V σ) a -
    (16 * c₂ * ε)⁻¹ * (2 * T ζ (e.residual mol L (U σ) (lU σ)) a +
      Fintype.card (Fin m × Fin 3) *
        ∑ p : Fin m × Fin 3, T (partialDeriv p ζ) (G σ (e (.inl p.1), p.2)) a)
  have hG := fun σ => (h.memH2 σ).hasH1Gradient.memLp_gradient
  have hU := fun σ => (h.memH2 σ).hasH1Gradient.memLp
  have hT0 : ∀ ζ u a, 0 ≤ T ζ u a := fun ζ u a => integral_nonneg fun y => sq_nonneg _
  -- The integral of the sum over all slices is positive.
  have hTi : ∀ {ζ : Config m → ℝ} {u : Config n → ℂ}, IsTest ζ → MemLp u 2 volume →
      Integrable (T ζ u) := fun hζ hu => (e.integral_average_translate hζ hu).1
  have hi1 := fun σ => hTi hζ (hU σ)
  have hi2 := fun σ => (hTi hζ (h.memLp_weight σ)).const_mul (16 * C)⁻¹
  have hi3 := fun σ => (((hTi hζ (h.memLp_residual σ)).const_mul 2).add
    ((integrable_finsetSum Finset.univ fun (p : Fin m × Fin 3) _ =>
      hTi (hζ.partialDeriv p) (hG σ (e (.inl p.1), p.2))).const_mul
        (Fintype.card (Fin m × Fin 3) : ℝ))).const_mul (16 * c₂ * ε)⁻¹
  have hφi : ∀ σ, Integrable (φ σ) := fun σ => ((hi1 σ).sub (hi2 σ)).sub (hi3 σ)
  have hφ : ∀ σ, ∫ a, φ σ a = (∫ a, T ζ (U σ) a) - (16 * C)⁻¹ * (∫ a, T ζ (V σ) a) -
      (16 * c₂ * ε)⁻¹ * (2 * (∫ a, T ζ (e.residual mol L (U σ) (lU σ)) a) +
        Fintype.card (Fin m × Fin 3) * ∑ p : Fin m × Fin 3,
          ∫ a, T (partialDeriv p ζ) (G σ (e (.inl p.1), p.2)) a) := by
    intro σ
    refine (integral_sub ((hi1 σ).sub (hi2 σ)) (hi3 σ)).trans ?_
    refine congrArg₂ (· - ·) ((integral_sub (hi1 σ) (hi2 σ)).trans ?_) ?_
    · rw [integral_const_mul]
    · rw [integral_const_mul]
      refine congrArg _ ((integral_add ((hTi hζ (h.memLp_residual σ)).const_mul 2)
        ((integrable_finsetSum Finset.univ fun (p : Fin m × Fin 3) _ =>
          hTi (hζ.partialDeriv p) (hG σ (e (.inl p.1), p.2))).const_mul _)).trans ?_)
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ =>
        hTi (hζ.partialDeriv p) (hG σ (e (.inl p.1), p.2))]
  have hζa : ∫ X, |ζ X| = 1 := by
    rw [← hζ1]
    exact integral_congr_ae (ae_of_all _ fun X => abs_of_nonneg (hζ0 X))
  have hpos : 0 < ∫ a, ∑ σ, φ σ a := by
    rw [integral_finsetSum _ fun σ _ => hφi σ]
    simp only [hφ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : M ≤ 2 * (∑ σ, ∫ a, T ζ (U σ) a) + C₁ * (ε * M) := by
      refine (Finset.sum_le_sum fun σ _ => hlow _ _ (h.memH2 σ).hasH1Gradient).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left h.slow hC₁) _
    have h2 : ∑ σ, ∫ a, T ζ (V σ) a ≤ C * M := by
      refine (Finset.sum_le_sum fun σ _ =>
        e.integral_average_translate_le hζ (h.memLp_weight σ)).trans ?_
      simpa only [hζa, one_pow, one_mul] using h.weight_le
    have h3 : ∑ σ, ∫ a, T ζ (e.residual mol L (U σ) (lU σ)) a ≤ ε * M := by
      refine (Finset.sum_le_sum fun σ _ =>
        e.integral_average_translate_le hζ (h.memLp_residual σ)).trans ?_
      simpa only [hζa, one_pow, one_mul] using h.residual_le
    have h4 : ∑ σ, ∑ p : Fin m × Fin 3,
        ∫ a, T (partialDeriv p ζ) (G σ (e (.inl p.1), p.2)) a ≤
        (∑ p : Fin m × Fin 3, (∫ X, |partialDeriv p ζ X|) ^ 2) * (ε * M) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h.slow (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      refine (e.integral_average_translate_le (hζ.partialDeriv p) (hG σ _)).trans
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact Finset.single_le_sum (f := fun p : Fin m × Fin 3 =>
        ∫ x, ‖G σ (e (.inl p.1), p.2) x‖ ^ 2) (fun p _ => integral_nonneg fun x => sq_nonneg _)
        (Finset.mem_univ p)
    exact slice_algebra hC hε hM0 hC₁ (by positivity) (by positivity) hε₀ h1 h2 h3 h4
  obtain ⟨a, ha⟩ : ∃ a, 0 < ∑ σ, φ σ a := by
    by_contra hc
    push Not at hc
    exact absurd hpos (not_lt.2 (integral_nonpos hc))
  rw [← e.joinSpin.sum_comp, Fintype.sum_prod_type] at ha
  obtain ⟨τ, hτ⟩ : ∃ τ, 0 < ∑ σ, φ (e.joinSpin (τ, σ)) a := by
    by_contra hc
    push Not at hc
    exact absurd ha (not_lt.2 (Finset.sum_nonpos fun τ _ => hc τ))
  have hζ' := Division.isTest_translate hζ a
  have hw : ∀ (u : Config n → ℂ) (y : Config q), Real.exp (β * ‖y‖) •
      e.average (fun X => ζ (X - a)) u y = e.average (fun X => ζ (X - a))
        (fun x => Real.exp (β * ‖e.staying x‖) • u x) y := fun u y =>
    (e.average_smul_staying _ (fun y => Real.exp (β * ‖y‖)) u y).symm
  have hres : ∀ σ, ∫ y, ‖mol.shifted L (e.average (fun X => ζ (X - a)) (U σ))
      (fun y => e.average (fun X => ζ (X - a)) (lU σ) y + ∑ p : Fin m × Fin 3,
        e.average (partialDeriv p fun X => ζ (X - a)) (G σ (e (.inl p.1), p.2)) y) y‖ ^ 2 ≤
      2 * T ζ (e.residual mol L (U σ) (lU σ)) a + Fintype.card (Fin m × Fin 3) *
        ∑ p : Fin m × Fin 3, T (partialDeriv p ζ) (G σ (e (.inl p.1), p.2)) a := by
    intro σ
    have h1 := e.integral_sq_shifted_average_le hζ' (G σ) (h.memH2 σ) (h.memLp_residual σ)
    simpa only [Division.partialDeriv_translate] using h1
  simp only [φ] at hτ
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hτ
  have hS1 : 0 ≤ ∑ σ, T ζ (V (e.joinSpin (τ, σ))) a := Finset.sum_nonneg fun σ _ => hT0 _ _ _
  have hS2 := Finset.sum_le_sum fun (σ : Spins q) (_ : σ ∈ Finset.univ) =>
    hres (e.joinSpin (τ, σ))
  have hS3 : 0 ≤ ∑ σ : Spins q, ∫ y, ‖mol.shifted L (e.average (fun X => ζ (X - a))
      (U (e.joinSpin (τ, σ)))) (fun y => e.average (fun X => ζ (X - a))
        (lU (e.joinSpin (τ, σ))) y + ∑ p : Fin m × Fin 3,
          e.average (partialDeriv p fun X => ζ (X - a))
            (G (e.joinSpin (τ, σ)) (e (.inl p.1), p.2)) y) y‖ ^ 2 :=
    Finset.sum_nonneg fun σ _ => integral_nonneg fun y => sq_nonneg _
  obtain ⟨hr1, hr2, hr3⟩ := slice_choice (by positivity : 0 < 16 * C)
    (by positivity : 0 < 16 * c₂ * ε) hS1 (hS3.trans hS2) hτ
  refine ⟨fun σ => e.average (fun X => ζ (X - a)) (U (e.joinSpin (τ, σ))), _, _,
    ⟨fun σ => e.hasH2Laplacian_average hζ' (h.memH2 _), fun π σ => ?_, hr1, fun σ => ?_, ?_,
      hS2.trans hr3, fun p hp σ j => ?_⟩⟩
  · filter_upwards [e.ae_join (h.antisymmetric π (e.joinSpin (τ, σ)))] with y hy
    simp only [Division.average, ← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae (hy.mono fun X hX => ?_)
    rw [e.joinSpin_comp, e.permute_join] at hX
    simp only [hX, smul_eq_mul]
    exact (mul_smul_comm _ _ _).symm
  · simp only [hw]
    exact (e.memLp_average hζ' (h.memLp_weight _)).2.1
  · simp only [hw]
    exact hr2
  · obtain ⟨ρ, hρ⟩ := hζ'.compact.isBounded.subset_ball 0
    have h1 : e.average (fun X => ζ (X - a)) (U (e.joinSpin (τ, σ))) =
        e.average (fun X => ζ (X - a))
          ({x | ‖e.leaving x‖ < ρ}.indicator (U (e.joinSpin (τ, σ)))) := by
      funext y
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      by_cases hX : ‖X‖ < ρ
      · simp only [Set.indicator, Set.mem_ofPred_eq, e.leaving_join, hX, ite_true]
      · have h2 : ζ (X - a) = 0 := by
          by_contra h3
          exact hX (mem_ball_zero_iff.1 (hρ (subset_tsupport (fun X => ζ (X - a)) h3)))
        simp only [h2, zero_smul]
    simp only [h1]
    exact e.vanishesWhen_average hζ' ((hU _).indicator
      (measurableSet_lt e.continuous_leaving.norm.measurable measurable_const).nullMeasurableSet)
        (h.zero p hp _ j ρ)

end MolecularGround
