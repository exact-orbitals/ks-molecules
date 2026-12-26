module

public import MolecularGround.Analysis.Attraction

/-!
# The space of the states

Combinations of states are states (`State.comb`), and the energy is a quadratic form on them
(`State.excess_comb`). The product with a smooth bounded function that is symmetric is a state
(`State.mul`). For smooth functions with `∑ aₖ² = 1` the energies of the products add up to the
energy and a term with the gradients of `aₖ` (`HasH1Gradient.sum_energyForm_smul`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A smooth function that is bounded with its first derivatives. -/
structure IsBoundedSmooth (a : EuclideanSpace ℝ ι → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  bounded : ∃ C, ∀ x, |a x| ≤ C
  bounded_deriv : ∃ C, ∀ q x, |partialDeriv q a x| ≤ C

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u : EuclideanSpace ℝ ι → F}
  {g : ι → EuclideanSpace ℝ ι → F} {a : EuclideanSpace ℝ ι → ℝ}

/-- The gradient of the product `a u`. -/
def mulGradient (a : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι → F)
    (g : ι → EuclideanSpace ℝ ι → F) (q : ι) (x : EuclideanSpace ℝ ι) : F :=
  a x • g q x + partialDeriv q a x • u x

lemma IsBoundedSmooth.memLp (ha : IsBoundedSmooth a) (hu : MemLp u 2 volume) :
    MemLp (fun x => a x • u x) 2 volume :=
  memLp_smul_of_bounded ha.smooth.continuous.aestronglyMeasurable ha.bounded.choose_spec hu

lemma IsBoundedSmooth.memLp_deriv (ha : IsBoundedSmooth a) (hu : MemLp u 2 volume)
    (q : ι) : MemLp (fun x => partialDeriv q a x • u x) 2 volume :=
  memLp_smul_of_bounded (contDiff_partialDeriv ha.smooth q).continuous.aestronglyMeasurable
    (ha.bounded_deriv.choose_spec q) hu

lemma HasH1Gradient.mul (h : HasH1Gradient u g) (ha : IsBoundedSmooth a) :
    HasH1Gradient (fun x => a x • u x) (mulGradient a u g) :=
  ⟨ha.memLp h.memLp, fun q => (ha.memLp (h.memLp_gradient q)).add (ha.memLp_deriv h.memLp q),
    h.weak_smul ha.smooth⟩

end Products

variable {mol : Molecule} {n : ℕ}

section Localization

variable {u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}

/-- **Localization.** -/
lemma HasH1Gradient.sum_energyForm_smul (h : HasH1Gradient u g) {κ : Type*} [Fintype κ]
    {a : κ → Config n → ℝ} (ha : ∀ k, IsBoundedSmooth (a k)) (h1 : ∀ x, ∑ k, a k x ^ 2 = 1) :
    ∑ k, energyForm mol (fun x => a k x • u x) (mulGradient (a k) u g) =
      energyForm mol u g + 1 / 2 * ∑ k, ∑ q, ∫ x, ‖partialDeriv q (a k) x • u x‖ ^ 2 := by
  have h2 : ∀ q x, ∑ k, a k x * partialDeriv q (a k) x = 0 := fun q x => by
    have h3 : partialDeriv q (fun x => ∑ k, a k x * a k x) x = 0 := by
      have h4 : (fun x => ∑ k, a k x * a k x) = fun _ => 1 := funext fun x => by
        simpa only [sq] using h1 x
      rw [h4]
      simp [partialDeriv]
    have hd := fun k => ((ha k).smooth.differentiable (by simp)) x
    have h6 := partialDeriv_sum (s := Finset.univ) (f := fun k x => a k x * a k x) (x := x)
      (fun k _ => (hd k).mul (hd k)) q
    rw [h3] at h6
    simp only [partialDeriv_mul (hd _) (hd _)] at h6
    have h5 : ∑ k, (a k x * partialDeriv q (a k) x + partialDeriv q (a k) x * a k x) =
        2 * ∑ k, a k x * partialDeriv q (a k) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  have i1 := fun k => (h.mul (ha k)).integrable_kinetic.add ((h.mul (ha k)).integrable_coulomb mol)
  have i2 := fun k q => ((ha k).memLp_deriv h.memLp q).integrable_norm_pow two_ne_zero
  have i3 := (integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ
    fun q _ => i2 k q).const_mul (1 / 2)
  have h3 : ∑ k, energyForm mol (fun x => a k x • u x) (mulGradient (a k) u g) =
      ∫ x, ((1 / 2 * ∑ q, ‖g q x‖ ^ 2 + mol.coulombEnergy x * ‖u x‖ ^ 2) +
        1 / 2 * ∑ k, ∑ q, ‖partialDeriv q (a k) x • u x‖ ^ 2) := by
    refine (integral_finsetSum _ fun k _ => i1 k).symm.trans
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    have h4 : ∀ k q, ‖mulGradient (a k) u g q x‖ ^ 2 = a k x ^ 2 * ‖g q x‖ ^ 2 +
        a k x * partialDeriv q (a k) x * (2 * ⟪g q x, u x⟫_ℝ) +
          ‖partialDeriv q (a k) x • u x‖ ^ 2 := fun k q => by
      rw [mulGradient, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h5 : ∑ k, ∑ q, a k x * partialDeriv q (a k) x * (2 * ⟪g q x, u x⟫_ℝ) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun q _ => by rw [← Finset.sum_mul, h2, zero_mul]
    have h6 : ∑ k, ∑ q, a k x ^ 2 * ‖g q x‖ ^ 2 = ∑ q, ‖g q x‖ ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
    have h7 : ∑ k, mol.coulombEnergy x * ‖a k x • u x‖ ^ 2 = mol.coulombEnergy x * ‖u x‖ ^ 2 := by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul,
        h1, one_mul]
    change ∑ k, (1 / 2 * ∑ q, ‖mulGradient (a k) u g q x‖ ^ 2 +
      mol.coulombEnergy x * ‖a k x • u x‖ ^ 2) = _
    simp only [h4, Finset.sum_add_distrib, h7, ← Finset.mul_sum (a := (1 / 2 : ℝ)), h5, h6]
    ring
  rw [h3]
  refine (integral_add (h.integrable_kinetic.add (h.integrable_coulomb mol)) i3).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun q _ => i2 k q]
  simp only [integral_finsetSum _ fun q _ => i2 _ q]
  rfl

end Localization

namespace State

variable (s t : State mol n) (E : ℝ)

/-- A state from its wave function and the gradient. -/
def of (ψ : Spins n → Config n → ℂ) (grad : Spins n → Fin n × Fin 3 → Config n → ℂ)
    (h : ∀ σ, HasH1Gradient (ψ σ) (grad σ)) (hψ : IsAntisymmetric ψ) : State mol n :=
  ⟨ψ, grad, h, hψ, fun σ => (h σ).integrable_coulomb mol⟩

/-- The square of the norm. -/
def normSq : ℝ := ∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2

/-- The energy above the level `E`, `⟨ψ, (H_n - E) ψ⟩`. -/
def excess : ℝ := s.energy - E * s.normSq

lemma energy_eq : s.energy = ∑ σ, energyForm mol (s.ψ σ) (s.grad σ) := rfl

lemma normSq_nonneg : 0 ≤ s.normSq :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The combination `a s + b t`. -/
def comb (a b : ℝ) : State mol n :=
  of (fun σ x => a • s.ψ σ x + b • t.ψ σ x) (fun σ q x => a • s.grad σ q x + b • t.grad σ q x)
    (fun σ => by
      have h := ((s.hasH1Gradient σ).const_smul a).sub ((t.hasH1Gradient σ).const_smul (-b))
      simpa only [neg_smul, sub_neg_eq_add] using h)
    fun π σ => by
      filter_upwards [s.antisymmetric π σ, t.antisymmetric π σ] with x hx hx'
      simp only [hx, hx', Complex.real_smul]
      ring

/-- The bilinear form of `H_n - E`. -/
def pairing : ℝ := ∑ σ, ∫ x, (1 / 2 * ∑ q, ⟪s.grad σ q x, t.grad σ q x⟫_ℝ +
  (mol.coulombEnergy x - E) * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ)

lemma integrable_pairing (σ : Spins n) :
    Integrable fun x => 1 / 2 * ∑ q, ⟪s.grad σ q x, t.grad σ q x⟫_ℝ +
      (mol.coulombEnergy x - E) * ⟪s.ψ σ x, t.ψ σ x⟫_ℝ := by
  have hs := s.hasH1Gradient σ
  have ht := t.hasH1Gradient σ
  have h1 := (integrable_finsetSum Finset.univ fun q _ => integrable_inner_of_memLp
    (hs.memLp_gradient q) (ht.memLp_gradient q)).const_mul (1 / 2)
  have h2 := integrable_inner_of_memLp (hs.memLp_coulombEnergy_smul (mol := mol)) ht.memLp
  have h3 := (integrable_inner_of_memLp hs.memLp ht.memLp).const_mul E
  refine (h1.add (h2.sub h3)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, real_inner_smul_left]
  ring

lemma excess_eq_pairing : s.excess E = s.pairing s E := by
  rw [excess, energy_eq, normSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs := s.hasH1Gradient σ
  rw [energyForm, ← integral_const_mul]
  refine (integral_sub (hs.integrable_kinetic.add (hs.integrable_coulomb mol))
    (hs.integrable_sq.const_mul E)).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [Pi.add_apply, real_inner_self_eq_norm_sq]
  ring

/-- **The energy is a quadratic form.** -/
lemma excess_comb (a b : ℝ) : (s.comb t a b).excess E =
    a ^ 2 * s.excess E + 2 * a * b * s.pairing t E + b ^ 2 * t.excess E := by
  simp only [excess_eq_pairing, pairing]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have i1 := (s.integrable_pairing s E σ).const_mul (a ^ 2)
  have i2 := (s.integrable_pairing t E σ).const_mul (2 * a * b)
  have i3 := (t.integrable_pairing t E σ).const_mul (b ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  rw [← integral_add i1 i2]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (integral_add (i1.add i2) i3)
  have h1 : ∀ z w : ℂ, ⟪a • z + b • w, a • z + b • w⟫_ℝ =
      a ^ 2 * ⟪z, z⟫_ℝ + 2 * a * b * ⟪z, w⟫_ℝ + b ^ 2 * ⟪w, w⟫_ℝ := fun z w => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm z w]
    ring
  simp only [comb, of, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The product with a symmetric function. -/
def mul {a : Config n → ℝ} (ha : IsBoundedSmooth a)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, a (permute π x) = a x) : State mol n :=
  of (fun σ x => a x • s.ψ σ x) (fun σ => mulGradient a (s.ψ σ) (s.grad σ))
    (fun σ => (s.hasH1Gradient σ).mul ha) fun π σ => by
      filter_upwards [s.antisymmetric π σ] with x hx
      simp only [hx, hs, Complex.real_smul]
      ring

variable {E}

/-- A level below the ground-state energy is a lower bound of the energy of all states. -/
lemma excess_nonneg (hE : (E : EReal) ≤ groundEnergy mol n) : 0 ≤ s.excess E := by
  rcases s.normSq_nonneg.eq_or_lt with h0 | h0
  · have h1 : ∀ σ, ∀ᵐ x, ‖s.ψ σ x‖ ^ 2 = 0 := fun σ => by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
        integral_nonneg fun x => sq_nonneg ‖s.ψ σ x‖).1 h0.symm σ (Finset.mem_univ σ)
      exact (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
        (s.hasH1Gradient σ).integrable_sq).1 h2
    rw [excess, ← h0, mul_zero, sub_zero, energy_eq]
    refine Finset.sum_nonneg fun σ _ => integral_nonneg_of_ae ?_
    filter_upwards [h1 σ] with x hx
    rw [hx, mul_zero, add_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => sq_nonneg _)
  · set c := (√s.normSq)⁻¹
    have hc : c ^ 2 * s.normSq = 1 := by
      rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    have h1 : (s.comb s c 0).normSq = 1 := by
      rw [← hc, normSq, normSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [comb, of, zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : E ≤ (s.comb s c 0).energy := by
      exact_mod_cast hE.trans (iInf_le (fun s : {s : State mol n // s.IsNormalized} =>
        (s.1.energy : EReal)) ⟨_, h1⟩)
    have h3 := s.excess_comb s E c 0
    rw [excess, h1] at h3
    have h4 : 0 ≤ c ^ 2 * s.excess E := by linarith
    exact nonneg_of_mul_nonneg_right h4 (by positivity)

/-- The density of the positions of all electrons, summed over the spins. -/
def totalDensity (x : Config n) : ℝ := ∑ σ, ‖s.ψ σ x‖ ^ 2

lemma totalDensity_nonneg (x : Config n) : 0 ≤ s.totalDensity x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma integrable_totalDensity : Integrable s.totalDensity :=
  integrable_finsetSum _ fun σ _ => (s.hasH1Gradient σ).integrable_sq

lemma tendsto_totalDensity {p : R3} (h : VanishesAt p s.ψ) (j : Fin n) :
    Tendsto (fun r => (∫ x in {x | ‖pos x j - p‖ < r}, s.totalDensity x) / r ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_finsetSum Finset.univ fun σ _ => h σ j
  rw [Finset.sum_const_zero] at h1
  refine h1.congr fun r => ?_
  simp only [dist_eq_norm]
  rw [← Finset.sum_div, ← integral_finsetSum _ fun σ _ =>
    (s.hasH1Gradient σ).integrable_sq.integrableOn]
  rfl

lemma normSq_eq : s.normSq = ∫ x, s.totalDensity x :=
  (integral_finsetSum _ fun σ _ => (s.hasH1Gradient σ).integrable_sq).symm

end State

end MolecularGround
