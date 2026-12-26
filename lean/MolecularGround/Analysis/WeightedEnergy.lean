module

public import MolecularGround.Analysis.Coulomb
public import MolecularGround.Analysis.Energy
public import MolecularGround.Statements.Removal

/-!
# Functions in `H²` with an exponential weight

Let `w` be in `H²`. If `e^F w` and `e^F (H_n - E) w` are in `L²` for a weight `F` whose gradient is
bounded where `w` is not zero, then `e^F w` is in `H¹`, and its norm there is bounded by these two
norms (`exists_weighted_energy`). The constant depends on the weight only through the bound on its
gradient. A solution of `H_n w = E w` in `H¹` is in `H²`
(`IsLocalizedSolution.exists_isH2Solution`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace

public section

namespace MolecularGround

lemma re_inner_eq (a b : ℂ) : (inner ℂ a b).re = ⟪a, b⟫_ℝ := by
  simp [Complex.inner, RCLike.inner_apply, mul_comm]

variable {mol : Molecule} {n : ℕ} {E : ℝ} {w l : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

/-- `w` is in `H²` and solves `H_n w = E w`. Its gradient is `g`. -/
@[expose] def IsH2Solution (mol : Molecule) {n : ℕ} (E : ℝ) (w : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) : Prop :=
  HasH2Laplacian w g fun x => (2 * (mol.coulombEnergy x - E)) • w x

lemma shifted_eq_zero (x : Config n) :
    mol.shifted E w (fun x => (2 * (mol.coulombEnergy x - E)) • w x) x = 0 := by
  simp only [Molecule.shifted]
  module

section Coulomb

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {u : Config n → F} {du : Fin n × Fin 3 → Config n → F}

/-- Hardy's inequality for an electron and a nucleus. -/
lemma HasH1Gradient.hardy_nucleus (h : HasH1Gradient u du) (j : Fin n) (c : R3) :
    MemLp (fun x => ‖pos x j - c‖⁻¹ • u x) 2 volume ∧
      ∫ x, ‖‖pos x j - c‖⁻¹ • u x‖ ^ 2 ≤ 4 * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
  have h1 := h.hardy (isRelative_posL j) c
  refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j => ∑ a, ∫ x, ‖du (j, a) x‖ ^ 2)
    (fun i _ => by positivity) (Finset.mem_univ j)

/-- The Coulomb energy of some of the electrons times a function in `H¹`. -/
lemma HasH1Gradient.memLp_coulombEnergy_select (h : HasH1Gradient u du) {k : ℕ} {e : Fin k → Fin n}
    (he : Function.Injective e) :
    MemLp (fun x => mol.coulombEnergy (select e x) • u x) 2 volume := by
  have h1 : ∀ j a, MemLp (fun x => mol.charge a • ‖pos x (e j) - mol.position a‖⁻¹ • u x) 2
      volume := fun j a => (h.hardy_nucleus (e j) _).1.const_smul (mol.charge a)
  have h2 : ∀ j k : Fin k, MemLp
      (fun x => (if j < k then ‖pos x (e j) - pos x (e k)‖⁻¹ else 0) • u x) 2 volume := by
    intro j k
    by_cases hjk : j < k
    · simpa [hjk] using (h.hardy (isRelative_sub (he.ne hjk.ne)) 0).1
    · simp [hjk]
  have h3 := (memLp_finsetSum Finset.univ fun j _ => memLp_finsetSum Finset.univ fun a _ =>
    h1 j a).neg.add (memLp_finsetSum Finset.univ fun j _ => memLp_finsetSum Finset.univ
      fun k _ => h2 j k)
  convert h3 using 2 with x
  have h4 : ∀ j, pos (select e x) j = pos x (e j) := fun _ => rfl
  simp only [Molecule.coulombEnergy, Molecule.potential, dist_eq_norm, Pi.add_apply, Pi.neg_apply,
    add_smul, neg_smul, Finset.sum_smul, smul_smul, div_eq_mul_inv, one_mul, h4]

lemma HasH1Gradient.memLp_coulombEnergy_smul (h : HasH1Gradient u du) :
    MemLp (fun x => mol.coulombEnergy x • u x) 2 volume := by
  have h1 : ∀ x : Config n, select id x = x := fun _ => rfl
  simpa only [h1] using h.memLp_coulombEnergy_select (mol := mol) Function.injective_id

end Coulomb

lemma HasH2Laplacian.memLp_shifted (h : HasH2Laplacian w g l) :
    MemLp (mol.shifted E w l) 2 volume := by
  refine ((h.memLp_laplacian.const_smul (-(1 / 2 : ℝ))).add
    ((h.hasH1Gradient.memLp_coulombEnergy_smul (mol := mol)).sub
      (h.hasH1Gradient.memLp.const_smul E))).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Molecule.shifted, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  module

/-- A function in `H¹` with `(H_n - E) w = f` in the weak sense, where `f` is in `L²`, is in
`H²`. -/
lemma HasH1Gradient.hasH2Laplacian_of_shifted {f : Config n → ℂ} (hw : HasH1Gradient w g)
    (hf : MemLp f 2 volume) (h : ∀ η : Config n → ℝ, IsTest η →
      ∫ x, (mol.hamiltonian η x - E * η x) • w x = ∫ x, η x • f x) :
    HasH2Laplacian w g fun x => (2 : ℝ) • ((mol.coulombEnergy x - E) • w x - f x) := by
  have hW : MemLp (fun x => (mol.coulombEnergy x - E) • w x) 2 volume := by
    refine ((hw.memLp_coulombEnergy_smul (mol := mol)).sub (hw.memLp.const_smul E)).ae_eq
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul]
  refine ⟨hw, (hW.sub hf).const_smul (2 : ℝ), fun η hη => ?_⟩
  have i1 : Integrable fun x => (-(1 / 2 : ℝ)) • Δ η x • w x :=
    (hη.laplacian.integrable_smul hw.memLp).smul (-(1 / 2 : ℝ))
  have h1 := h η hη
  have e1 : ∀ x, (mol.hamiltonian η x - E * η x) • w x = (-(1 / 2 : ℝ)) • Δ η x • w x +
      η x • (mol.coulombEnergy x - E) • w x := fun x => by
    simp only [Molecule.hamiltonian]
    module
  have e2 : ∀ x, η x • (2 : ℝ) • ((mol.coulombEnergy x - E) • w x - f x) =
      (2 : ℝ) • (η x • (mol.coulombEnergy x - E) • w x - η x • f x) := fun x => by module
  simp only [e1] at h1
  rw [integral_add i1 (hη.integrable_smul hW), integral_smul] at h1
  simp only [e2]
  rw [integral_smul, integral_sub (hη.integrable_smul hW) (hη.integrable_smul hf), ← h1]
  module

lemma shifted_of_equation (f : Config n → ℂ) (x : Config n) :
    mol.shifted E w (fun x => (2 : ℝ) • ((mol.coulombEnergy x - E) • w x - f x)) x = f x := by
  simp only [Molecule.shifted]
  module

/-- A solution is in `H²`. -/
lemma IsLocalizedSolution.exists_isH2Solution (h : IsLocalizedSolution mol E w) :
    ∃ g, IsH2Solution mol E w g := by
  obtain ⟨g, hg⟩ := h.memH1
  have h1 := hg.hasH2Laplacian_of_shifted (mol := mol) (E := E) (f := fun _ => 0) MemLp.zero'
    fun η hη => by simpa using h.equation η hη
  refine ⟨g, ?_⟩
  simpa only [IsH2Solution, sub_zero, smul_smul] using h1

/-- The attraction is small compared to `∑ 1/|xⱼ - Rₐ|²`. -/
lemma neg_coulombEnergy_le (mol : Molecule) {ε : ℝ} (hε : 0 < ε) (x : Config n) :
    -mol.coulombEnergy x ≤ ∑ j, ∑ a, (ε * ‖pos x j - mol.position a‖⁻¹ ^ 2 +
      mol.charge a ^ 2 / (4 * ε)) := by
  have h1 : 0 ≤ ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  have h2 : ∑ j, mol.potential (pos x j) ≤ ∑ j, ∑ a, (ε * ‖pos x j - mol.position a‖⁻¹ ^ 2 +
      mol.charge a ^ 2 / (4 * ε)) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    rw [dist_eq_norm, div_eq_mul_inv]
    set t := ‖pos x j - mol.position a‖⁻¹
    have h3 : ε * t ^ 2 + mol.charge a ^ 2 / (4 * ε) - mol.charge a * t =
        (2 * ε * t - mol.charge a) ^ 2 / (4 * ε) := by
      field_simp
      ring
    have h4 : 0 ≤ (2 * ε * t - mol.charge a) ^ 2 / (4 * ε) := by positivity
    linarith
  rw [Molecule.coulombEnergy]
  linarith

/-- The energy bound for a function that is cut off. -/
lemma exists_energy_bound (mol : Molecule) (n : ℕ) (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
    ∀ ζ : Config n → ℝ, IsTest ζ →
      ∑ i, ∫ x, ‖ζ x • g i x + partialDeriv i ζ x • w x‖ ^ 2 ≤
        2 * (∑ i, ∫ x, partialDeriv i ζ x ^ 2 * ‖w x‖ ^ 2) + (C * ∫ x, ‖ζ x • w x‖ ^ 2) +
          ∫ x, ‖ζ x • mol.shifted E w l x‖ ^ 2 := by
  set ε : ℝ := (16 * ((n : ℝ) * mol.numNuclei + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  set B : ℝ := ∑ _j : Fin n, ∑ a, mol.charge a ^ 2 / (4 * ε) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨4 * (B + |E| + 1), by positivity, fun w l g h ζ hζ => ?_⟩
  have hH := h.hasH1Gradient
  have mem : ∀ {b : Config n → ℝ} {v : Config n → ℂ}, IsTest b → MemLp v 2 volume →
      MemLp (fun x => b x • v x) 2 volume := fun hb hv =>
    memLp_smul_of_compact hb.smooth.continuous hb.compact hv
  have h1 := h.sum_integral_sq_smul hζ
  have hζH : HasH1Gradient (fun x => ζ x • w x)
      fun i x => ζ x • g i x + partialDeriv i ζ x • w x :=
    ⟨mem hζ hH.memLp,
      fun i => (mem hζ (hH.memLp_gradient i)).add (mem (hζ.partialDeriv i) hH.memLp),
      hH.weak_smul hζ.smooth⟩
  set S := ∑ i, ∫ x, ‖ζ x • g i x + partialDeriv i ζ x • w x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have i1 := sq hζH.memLp
  have i2 := fun j a => sq (hζH.hardy_nucleus j (mol.position a)).1
  have i3 := sq (mem hζ (h.memLp_shifted (mol := mol) (E := E)))
  have i4 := (integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ
    fun a _ => i2 j a).const_mul (2 * ε)
  have i5 : Integrable fun x => 2 * ε * (∑ j, ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • ζ x • w x‖ ^ 2) +
      2 * (B + |E| + 1) * ‖ζ x • w x‖ ^ 2 := i4.add (i1.const_mul _)
  -- The potential energy.
  have h2 : -∫ x, ζ x ^ 2 * ⟪l x, w x⟫_ℝ ≤
      ∫ x, ((2 * ε * (∑ j, ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • ζ x • w x‖ ^ 2) +
        2 * (B + |E| + 1) * ‖ζ x • w x‖ ^ 2) + 1 / 2 * ‖ζ x • mol.shifted E w l x‖ ^ 2) := by
    rw [← integral_neg]
    refine integral_mono ?_ (i5.add (i3.const_mul _)) fun x => ?_
    · have i3 := integrable_inner_of_memLp (mem hζ h.memLp_laplacian) (mem hζ hH.memLp)
      refine i3.neg.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.neg_apply, real_inner_smul_left, real_inner_smul_right]
      ring
    · have h3 := neg_coulombEnergy_le mol hε0 x
      have h4 : -(ζ x ^ 2 * ⟪l x, w x⟫_ℝ) = 2 * (-mol.coulombEnergy x + E) * ‖ζ x • w x‖ ^ 2 +
          2 * ⟪ζ x • mol.shifted E w l x, ζ x • w x⟫_ℝ := by
        rw [Molecule.shifted, ← real_inner_self_eq_norm_sq]
        simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left]
        ring
      have h10 : 2 * ⟪ζ x • mol.shifted E w l x, ζ x • w x⟫_ℝ ≤
          2 * ‖ζ x • w x‖ ^ 2 + 1 / 2 * ‖ζ x • mol.shifted E w l x‖ ^ 2 := by
        nlinarith [real_inner_le_norm (ζ x • mol.shifted E w l x) (ζ x • w x),
          sq_nonneg (‖ζ x • mol.shifted E w l x‖ - 2 * ‖ζ x • w x‖)]
      have h5 : ∑ j, ∑ a, (ε * ‖pos x j - mol.position a‖⁻¹ ^ 2 +
          mol.charge a ^ 2 / (4 * ε)) =
            ε * (∑ j, ∑ a, ‖pos x j - mol.position a‖⁻¹ ^ 2) + B := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, hB]
      have h6 : ∑ j, ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • ζ x • w x‖ ^ 2 =
          (∑ j, ∑ a, ‖pos x j - mol.position a‖⁻¹ ^ 2) * ‖ζ x • w x‖ ^ 2 := by
        simp only [norm_smul _ (ζ x • w x), mul_pow, norm_inv, norm_norm, Finset.sum_mul]
      simp only
      rw [h4, h6]
      rw [h5] at h3
      have h7 : 2 * (-mol.coulombEnergy x + E) ≤
          2 * ε * (∑ j, ∑ a, ‖pos x j - mol.position a‖⁻¹ ^ 2) + 2 * (B + |E|) := by
        linarith [le_abs_self E]
      have h11 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖ζ x • w x‖)
      linarith
  have h8 : ∫ x, (∑ j, ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • ζ x • w x‖ ^ 2) ≤
      (n : ℝ) * mol.numNuclei * (4 * S) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => i2 j a]
    simp only [integral_finsetSum _ fun a _ => i2 _ a]
    calc _ ≤ ∑ _j : Fin n, ∑ _a : Fin mol.numNuclei, 4 * S :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => (hζH.hardy_nucleus j _).2
      _ = _ := by simp; ring
  rw [integral_add i5 (i3.const_mul _), integral_add i4 (i1.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at h2
  have h9 : 2 * ε * ((n : ℝ) * mol.numNuclei * (4 * S)) ≤ 1 / 2 * S := by
    have h10 : 2 * ε * ((n : ℝ) * mol.numNuclei * 4) ≤ 1 / 2 := by
      rw [hε]
      have : (0 : ℝ) ≤ (n : ℝ) * mol.numNuclei := by positivity
      rw [show 2 * (16 * ((n : ℝ) * mol.numNuclei + 1))⁻¹ * ((n : ℝ) * mol.numNuclei * 4) =
        1 / 2 * (((n : ℝ) * mol.numNuclei) / ((n : ℝ) * mol.numNuclei + 1)) by field_simp; ring]
      have h11 : ((n : ℝ) * mol.numNuclei) / ((n : ℝ) * mol.numNuclei + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith)
      linarith
    calc _ = 2 * ε * ((n : ℝ) * mol.numNuclei * 4) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h10 hS0
  have h12 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * ε)
  linarith

/-- **Weighted energy.** If `e^F w` and `e^F (H_n - E) w` are in `L²`, then `e^F w` is in `H¹`, and
the norm of its gradient is bounded by these two norms. The constant depends on `F` only through the
bound `M` of `|∇F|²` where `w` is not zero. -/
theorem exists_weighted_energy (mol : Molecule) (n : ℕ) (E M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
    ∀ F : Config n → ℝ, ContDiff ℝ ∞ F → (∀ x, w x ≠ 0 → ∑ i, partialDeriv i F x ^ 2 ≤ M) →
      MemLp (fun x => Real.exp (F x) • w x) 2 volume →
      MemLp (fun x => Real.exp (F x) • mol.shifted E w l x) 2 volume →
      HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w g) ∧
        ∑ i, ∫ x, ‖weightedGradient F w g i x‖ ^ 2 ≤ C * ((∫ x, ‖Real.exp (F x) • w x‖ ^ 2) +
          ∫ x, ‖Real.exp (F x) • mol.shifted E w l x‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_energy_bound mol n E
  obtain ⟨χ, C₁, hC₁, hχ, hχ1, hχt, hχd, -⟩ := exists_cutoff (Fin n × Fin 3)
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set A : ℝ := 2 * (2 * (N * C₁ ^ 2 + |M|)) + C₀ + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨N * A, by positivity, fun w l g h F hF hM hu hs => ?_⟩
  have hH := h.hasH1Gradient
  have he : ContDiff ℝ ∞ fun x => Real.exp (F x) := Real.contDiff_exp.comp hF
  have hd : ∀ i x, partialDeriv i (fun x => Real.exp (F x)) x =
      Real.exp (F x) * partialDeriv i F x := fun i x =>
    partialDeriv_exp (hF.differentiable (by simp) x) i
  have hgrad : ∀ i x, Real.exp (F x) • g i x + partialDeriv i (fun x => Real.exp (F x)) x • w x =
      weightedGradient F w g i x := fun i x => by
    rw [hd, weightedGradient, smul_add, smul_smul]
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  set I := ∫ x, ‖Real.exp (F x) • w x‖ ^ 2 with hI
  set J := ∫ x, ‖Real.exp (F x) • mol.shifted E w l x‖ ^ 2 with hJ
  have hI0 : 0 ≤ I := by positivity
  have hJ0 : 0 ≤ J := by positivity
  -- The weight with a cutoff.
  let ζ : ℕ → Config n → ℝ := fun k x => χ k x * Real.exp (F x)
  have hζ : ∀ k, IsTest (ζ k) := fun k => ⟨(hχ k).smooth.mul he, (hχ k).compact.mul_right⟩
  have hζd : ∀ k i x, partialDeriv i (ζ k) x =
      (χ k x * partialDeriv i F x + partialDeriv i (χ k) x) * Real.exp (F x) := by
    intro k i x
    rw [partialDeriv_mul ((hχ k).smooth.differentiable (by simp) x)
      (he.differentiable (by simp) x), hd]
    ring
  let v : ℕ → Fin n × Fin 3 → Config n → ℂ := fun k i x =>
    ζ k x • g i x + partialDeriv i (ζ k) x • w x
  have hv : ∀ k i, MemLp (v k i) 2 volume := fun k i =>
    (memLp_smul_of_compact (hζ k).smooth.continuous (hζ k).compact (hH.memLp_gradient i)).add
      (memLp_smul_of_compact ((hζ k).partialDeriv i).smooth.continuous
        ((hζ k).partialDeriv i).compact hH.memLp)
  have hC₁k : ∀ k : ℕ, C₁ / (k + 1) ≤ C₁ := fun k =>
    div_le_self hC₁ (by linarith [k.cast_nonneg (α := ℝ)])
  have hb : ∀ k, ∑ i, ∫ x, ‖v k i x‖ ^ 2 ≤ A * (I + J) := by
    intro k
    refine (h0 w l g h (ζ k) (hζ k)).trans ?_
    have h1 : ∀ {v : Config n → ℂ}, MemLp (fun x => Real.exp (F x) • v x) 2 volume →
        ∫ x, ‖ζ k x • v x‖ ^ 2 ≤ ∫ x, ‖Real.exp (F x) • v x‖ ^ 2 := by
      intro v hv
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (sq hv)
        (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      simp only [ζ, mul_smul]
      rw [norm_smul (χ k x), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k x)
    have h2 : ∀ i, Integrable fun x => partialDeriv i (ζ k) x ^ 2 * ‖w x‖ ^ 2 := by
      intro i
      refine (sq (memLp_smul_of_compact ((hζ k).partialDeriv i).smooth.continuous
        ((hζ k).partialDeriv i).compact hH.memLp)).congr (ae_of_all _ fun x => ?_)
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : ∑ i, ∫ x, partialDeriv i (ζ k) x ^ 2 * ‖w x‖ ^ 2 ≤
        2 * (N * C₁ ^ 2 + |M|) * I := by
      rw [← integral_finsetSum _ fun i _ => h2 i, hI, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun i _ => h2 i) ((sq hu).const_mul _)
        fun x => ?_
      by_cases hx : w x = 0
      · simp [hx]
      simp only
      rw [← Finset.sum_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h4 : ∀ i, partialDeriv i (ζ k) x ^ 2 ≤
          2 * (C₁ ^ 2 + partialDeriv i F x ^ 2) * Real.exp (F x) ^ 2 := by
        intro i
        rw [hζd, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h5 : (χ k x * partialDeriv i F x) ^ 2 ≤ partialDeriv i F x ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hχ1 k x))
        have h6 : partialDeriv i (χ k) x ^ 2 ≤ C₁ ^ 2 :=
          sq_le_sq.2 (((hχd k i x).trans (hC₁k k)).trans (le_abs_self _))
        nlinarith [sq_nonneg (χ k x * partialDeriv i F x - partialDeriv i (χ k) x)]
      calc _ ≤ ∑ i, 2 * (C₁ ^ 2 + partialDeriv i F x ^ 2) * Real.exp (F x) ^ 2 :=
            Finset.sum_le_sum fun i _ => h4 i
        _ = 2 * (N * C₁ ^ 2 + ∑ i, partialDeriv i F x ^ 2) * Real.exp (F x) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := by
            have := (hM x hx).trans (le_abs_self M)
            gcongr
    have h4 : C₀ * ∫ x, ‖ζ k x • w x‖ ^ 2 ≤ C₀ * I := mul_le_mul_of_nonneg_left (h1 hu) hC₀
    have h5 : ∫ x, ‖ζ k x • mol.shifted E w l x‖ ^ 2 ≤ J := h1 hs
    have h6 : 0 ≤ (2 * (2 * (N * C₁ ^ 2 + |M|)) + C₀) * J := by positivity
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two) h4) h5).trans ?_
    rw [hA]
    linarith
  -- The limit of the cutoffs.
  have hlim : ∀ i x, Tendsto (fun k => v k i x) atTop (𝓝 (weightedGradient F w g i x)) := by
    intro i x
    have h1 : Tendsto (fun k => χ k x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((hχt x).mono fun k hk => hk.symm)
    have h2 : Tendsto (fun k => partialDeriv i (χ k) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => hχd k i x) ?_
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C₁
    have h3 : Tendsto (fun k => (χ k x * Real.exp (F x)) • g i x +
        ((χ k x * partialDeriv i F x + partialDeriv i (χ k) x) * Real.exp (F x)) • w x) atTop
        (𝓝 ((1 * Real.exp (F x)) • g i x +
          ((1 * partialDeriv i F x + 0) * Real.exp (F x)) • w x)) :=
      ((h1.mul_const _).smul_const _).add
        ((((h1.mul_const _).add h2).mul_const _).smul_const _)
    simp only [v, hζd, ζ]
    convert h3 using 2
    rw [weightedGradient, smul_add, smul_smul]
    simp [mul_comm]
  have hgm : ∀ i, MemLp (weightedGradient F w g i) 2 volume ∧
      ∫ x, ‖weightedGradient F w g i x‖ ^ 2 ≤ A * (I + J) := fun i => by
    refine memLp_of_tendsto (hv · i) (ae_of_all _ (hlim i)) fun k => ?_
    exact (Finset.single_le_sum (f := fun i => ∫ x, ‖v k i x‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ i)).trans (hb k)
  refine ⟨⟨hu, fun i => (hgm i).1, ?_⟩, ?_⟩
  · have h1 := hH.weak_smul he
    simpa only [hgrad] using h1
  · calc _ ≤ ∑ _i : Fin n × Fin 3, A * (I + J) := Finset.sum_le_sum fun i _ => (hgm i).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, mul_assoc]

end MolecularGround
