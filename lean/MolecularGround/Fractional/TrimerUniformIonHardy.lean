module

public import MolecularGround.Fractional.TrimerUniformIonTail
public import MolecularGround.Fractional.TrimerIonMomentTail
public import MolecularGround.Analysis.StretchedSolution
public import MolecularGround.Analysis.PairSourceBounds
public import MolecularGround.Analysis.Mixture

/-! The uniform weighted Hardy cost of the actual ionic spectator tail. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The compact weighted-energy estimate has no dependence on the positions
of the nuclei. -/
private def ionCompactEnergyConstant (mol : Molecule) (n : ℕ) (E : ℝ) : ℝ :=
  let ε := (16 * ((n : ℝ) * mol.numNuclei + 1))⁻¹
  let B := ∑ _j : Fin n, ∑ a, mol.charge a ^ 2 / (4 * ε)
  4 * (B + |E| + 1)

private lemma ion_compactEnergyBound (mol : Molecule) (n : ℕ) (E : ℝ) :
    let C := ionCompactEnergyConstant mol n E
    ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
    ∀ ζ : Config n → ℝ, IsTest ζ →
      ∑ i, ∫ x, ‖ζ x • g i x + partialDeriv i ζ x • w x‖ ^ 2 ≤
        2 * (∑ i, ∫ x, partialDeriv i ζ x ^ 2 * ‖w x‖ ^ 2) + (C * ∫ x, ‖ζ x • w x‖ ^ 2) +
          ∫ x, ‖ζ x • mol.shifted E w l x‖ ^ 2 := by
  set ε : ℝ := (16 * ((n : ℝ) * mol.numNuclei + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  set B : ℝ := ∑ _j : Fin n, ∑ a, mol.charge a ^ 2 / (4 * ε) with hB
  have hB0 : 0 ≤ B := by positivity
  intro C w l g h ζ hζ
  have hC : C = 4 * (B + |E| + 1) := rfl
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
  rw [hC]
  linarith

private theorem ion_weightedEnergyBound (n : ℕ) (C₀ M : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (mol : Molecule) (E : ℝ), ionCompactEnergyConstant mol n E ≤ C₀ →
    ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
    ∀ F : Config n → ℝ, ContDiff ℝ ∞ F → (∀ x, w x ≠ 0 → ∑ i, partialDeriv i F x ^ 2 ≤ M) →
      MemLp (fun x => Real.exp (F x) • w x) 2 volume →
      MemLp (fun x => Real.exp (F x) • mol.shifted E w l x) 2 volume →
      HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w g) ∧
        ∑ i, ∫ x, ‖weightedGradient F w g i x‖ ^ 2 ≤ C * ((∫ x, ‖Real.exp (F x) • w x‖ ^ 2) +
          ∫ x, ‖Real.exp (F x) • mol.shifted E w l x‖ ^ 2) := by
  obtain ⟨χ, C₁, hC₁, hχ, hχ1, hχt, hχd, -⟩ := exists_cutoff (Fin n × Fin 3)
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set A : ℝ := 2 * (2 * (N * C₁ ^ 2 + |M|)) + C₀ + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨N * A, by positivity, fun mol E hConstant w l g h F hF hM hu hs => ?_⟩
  have h0 := ion_compactEnergyBound mol n E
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
    have h4 : ionCompactEnergyConstant mol n E * ∫ x, ‖ζ k x • w x‖ ^ 2 ≤ C₀ * I :=
      (mul_le_mul_of_nonneg_right hConstant (by positivity)).trans
        (mul_le_mul_of_nonneg_left (h1 hu) hC₀)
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


/-- The jointly smooth ionic weight with displacement linear in D. -/
def ionTailExponent (b D : ℝ) (y : Config 2) : ℝ :=
  (b / 2) * (roundLength y - (6 * D + 387))

private theorem ionConstant_le {D : ℝ} (mol : EquilateralTrimer D) {E : ℝ} (hE : |E| ≤ 5) :
    ionCompactEnergyConstant mol.molecule 2 E ≤ 696 := by
  have hCalc : ionCompactEnergyConstant mol.molecule 2 E = 4 * (168 + |E| + 1) := by
    simp only [ionCompactEnergyConstant, EquilateralTrimer.molecule]
    norm_num [Finset.sum_const]
    have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have h3' : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by exact_mod_cast h3
    change (2 : ℝ) * (((Finset.univ : Finset (Fin 3)).card : ℝ) * 28) = 168
    rw [h3']
    norm_num
  rw [hCalc]
  linarith

/-- The same actual equilateral ionic wave times the joint shifted weight
has uniform L² and spectator gradient bounds. -/
theorem equilateralIon_uniform_weightedH1 :
    ∃ D₀ b K G : ℝ, 1 ≤ D₀ ∧ 0 < b ∧ 0 ≤ K ∧ 0 ≤ G ∧
      ∀ D ≥ D₀, ∀ (mol : EquilateralTrimer D), (∀ a, ‖mol.position a‖ ≤ D) →
      ∀ (ion : State mol.molecule 2), ion.IsGround → ∀ σ,
      let W := fun y => Real.exp (ionTailExponent b D y) • ion.ψ σ y
      ∃ g, HasH1Gradient W g ∧ (∫ y, ‖W y‖ ^ 2) ≤ K ∧
        (∑ q, ∫ y, ‖g q y‖ ^ 2) ≤ G := by
  obtain ⟨Dr, b, K, hDr, hb, hK, hTail⟩ := equilateralIon_uniform_displacedTail
  obtain ⟨Dl, _, hLower⟩ := Trimer.low_sector_lower (ε := 1) (by norm_num)
  obtain ⟨Du, _, hUpper⟩ := Trimer.low_sector_upper (ε := 1) (by norm_num)
  obtain ⟨C, hC, hWE⟩ := ion_weightedEnergyBound 2 696 ((b / 2) ^ 2) (by norm_num)
  let D₀ := max Dr (max Dl Du)
  refine ⟨D₀, b, 2 * K, C * (2 * K), hDr.trans (le_max_left _ _), hb, by positivity,
    by positivity, fun D hD mol hNuc ion hi σ => ?_⟩
  have hD1 : 1 ≤ D := (hDr.trans (le_max_left _ _)).trans hD
  have hD₀ : 0 < D := zero_lt_one.trans_le hD1
  have hDL := (le_max_left Dl Du).trans ((le_max_right Dr _).trans hD)
  have hDU := (le_max_right Dl Du).trans ((le_max_right Dr _).trans hD)
  have hLo := (hLower D hDL mol).1
  have hUp := (hUpper D hDU mol).1
  rw [← hi.2, EReal.coe_le_coe_iff] at hLo hUp
  have hInv : 1 / D ≤ 1 := (div_le_one hD₀).mpr hD1
  have hE : |ion.energy| ≤ 5 := by
    apply abs_le.mpr
    rw [show (3:ℝ) / D = 3 * (1 / D) by ring] at hLo hUp
    exact ⟨by linarith only [hLo, hInv], by linarith only [hUp, show 0 ≤ 1 / D by positivity]⟩
  let t := 3 * D + 193
  let Wj := fun j (y : Config 2) => Real.exp (b * (powerAt j (1/2) y - t)) • ion.ψ σ y
  let F := ionTailExponent b D
  let W := fun y => Real.exp (F y) • ion.ψ σ y
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_roundLength.sub contDiff_const)
  have hDeriv (y : Config 2) (_ : ion.ψ σ y ≠ 0) : ∑ q, partialDeriv q F y ^ 2 ≤ (b / 2) ^ 2 := by
    have hEq (q : Fin 2 × Fin 3) :
        partialDeriv q F y = (b / 2) * partialDeriv q roundLength y := by
      rw [show F = fun x => (b/2) * (roundLength x - (6*D+387)) from rfl,
        partialDeriv_const_mul (contDiff_roundLength.sub contDiff_const)]
      simp only [partialDeriv, fderiv_sub_const]
    simp only [hEq, mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (sum_partialDeriv_roundLength_sq_le y)
  have hT (j : Fin 2) : MemLp (Wj j) 2 volume ∧ (∫ y, ‖Wj j y‖ ^ 2) ≤ K :=
    hTail D ((le_max_left _ _).trans hD) mol hNuc ion hi j σ
  have hDom (y : Config 2) : ‖W y‖ ≤ max (‖Wj 0 y‖) (‖Wj 1 y‖) := by
    have hL : roundLength y ≤ 1 + (powerAt 0 (1/2) y + powerAt 1 (1/2) y) :=
      (roundLength_le y).trans (add_le_add_right ((norm_config_pair_le y).trans
        (add_le_add (norm_pos_le_half y 0) (norm_pos_le_half y 1))) _)
    have hb₂ : 0 ≤ b / 2 := by positivity
    rcases le_total (powerAt 1 (1/2) y) (powerAt 0 (1/2) y) with H | H
    · refine (le_max_of_le_left ?_)
      simp only [W, Wj, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      dsimp [F, ionTailExponent, t]
      nlinarith only [mul_le_mul_of_nonneg_left hL hb₂, mul_le_mul_of_nonneg_left H hb₂]
    · refine (le_max_of_le_right ?_)
      simp only [W, Wj, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      dsimp [F, ionTailExponent, t]
      nlinarith only [mul_le_mul_of_nonneg_left hL hb₂, mul_le_mul_of_nonneg_left H hb₂]
  have hW : MemLp W 2 volume := (((hT 0).1.norm).add (hT 1).1.norm).mono
    ((Real.continuous_exp.comp hF.continuous).aestronglyMeasurable.smul
      (ion.hasH1Gradient σ).memLp.aestronglyMeasurable) (ae_of_all _ fun y => by
        have h := max_le (le_add_of_nonneg_right (norm_nonneg (Wj 1 y)))
          (le_add_of_nonneg_left (norm_nonneg (Wj 0 y)))
        exact (hDom y).trans (h.trans (Real.le_norm_self _)))
  have hWK : (∫ y, ‖W y‖ ^ 2) ≤ 2 * K := by
    have h0 := (hT 0).1.integrable_norm_pow two_ne_zero
    have h1 := (hT 1).1.integrable_norm_pow two_ne_zero
    have H := integral_mono (hW.integrable_norm_pow two_ne_zero) (h0.add h1) fun y => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hDom y) 2
      rcases le_total ‖Wj 0 y‖ ‖Wj 1 y‖ with hR | hL
      · rw [max_eq_right hR] at h
        exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
      · rw [max_eq_left hL] at h
        exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
    simp only [Pi.add_apply] at H
    rw [integral_add h0 h1] at H
    linarith only [H, (hT 0).2, (hT 1).2]
  let ψ := ion.ψ σ
  let g := ion.grad σ
  let l := fun x => (2 * (mol.molecule.coulombEnergy x - ion.energy)) • ψ x
  have hH : HasH2Laplacian ψ g l :=
    (ion.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      ion.equation hi.2.le hi.excess_eq_zero σ hη
  have hZero (y : Config 2) : mol.molecule.shifted ion.energy ψ l y = 0 := shifted_eq_zero y
  have hS : MemLp (fun y => Real.exp (F y) • mol.molecule.shifted ion.energy ψ l y) 2 volume := by
    simp only [hZero, smul_zero]
    exact MemLp.zero'
  obtain ⟨hg, hG⟩ := hWE mol.molecule ion.energy (ionConstant_le mol hE)
    ψ l g hH F hF hDeriv hW hS
  simp only [hZero, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, add_zero] at hG
  exact ⟨_, hg, hWK, hG.trans (mul_le_mul_of_nonneg_left hWK hC)⟩

private theorem equilateral_totalCharge {D : ℝ} (mol : EquilateralTrimer D) :
    totalCharge mol.molecule = 3 := by
  unfold totalCharge
  simp only [EquilateralTrimer.molecule, Finset.sum_const, nsmul_eq_mul, mul_one]
  change ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3
  have h : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  exact_mod_cast h

/-- The monopole-removed Coulomb multiplier on the normalized actual
ionic state is exponentially small on the far spectator region.
The exponent and prefactor are independent of D, beyond the explicit
tag radius `24 * D + 1548`. -/
theorem equilateralIon_uniform_farHardy :
    ∃ D₀ a H : ℝ, 1 ≤ D₀ ∧ 0 < a ∧ 0 ≤ H ∧
      ∀ D ≥ D₀, ∀ (mol : EquilateralTrimer D), (∀ k, ‖mol.position k‖ ≤ D) →
      ∀ (ion : State mol.molecule 2), ion.IsGround → ∀ (σ : Spins 2) (X : Config 1),
      24 * D + 1548 ≤ ‖pos X 0‖ →
      let r := ‖pos X 0‖
      let S := {y : Config 2 | ∃ j : Fin 2, r / 2 < ‖pos y j‖}
      let Z := S.indicator fun y => (mol.molecule.tagEnergy X y + 1 / r) • ion.ψ σ y
      MemLp Z 2 volume ∧ Real.sqrt (∫ y, ‖Z y‖ ^ 2) ≤ H * Real.exp (-a * r) := by
  obtain ⟨D₀, b, K, G, hD₀, hb, hK, hG, hWeight⟩ := equilateralIon_uniform_weightedH1
  let H := Real.sqrt (12 * G + 147 * K)
  refine ⟨D₀, b / 8, H, hD₀, by positivity, Real.sqrt_nonneg _,
    fun D hD mol hNuc ion hi σ X hR => ?_⟩
  let r := ‖pos X 0‖
  let S := {y : Config 2 | ∃ j : Fin 2, r / 2 < ‖pos y j‖}
  let A := fun y : Config 2 => mol.molecule.tagEnergy X y + 1 / r
  let W := fun y => Real.exp (ionTailExponent b D y) • ion.ψ σ y
  let Z := S.indicator fun y => A y • ion.ψ σ y
  let U := fun y => A y • W y
  have hr1 : 1 ≤ r := by linarith only [hR, hD₀.trans hD]
  have hr₀ : 0 < r := zero_lt_one.trans_le hr1
  have hN (k : Fin mol.molecule.numNuclei) : ‖mol.molecule.position k‖ ≤ r / 2 := by
    have h := hNuc k
    change ‖mol.position k‖ ≤ _
    linarith only [h, hR, hD₀.trans hD]
  have hS : MeasurableSet S := by
    have he : S = ⋃ j : Fin 2, {y : Config 2 | r / 2 < ‖pos y j‖} := by ext y; simp [S]
    rw [he]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      (continuous_pos j).norm.measurable
  have hQ := equilateral_totalCharge mol
  obtain ⟨g, hg, hW, hgB⟩ := hWeight D hD mol hNuc ion hi σ
  have hZ : MemLp Z 2 volume :=
    (tagMonopole_hardy hQ X hr₀ hN (ion.hasH1Gradient σ)).1.indicator hS.nullMeasurableSet
  have hU' := tagMonopole_hardy hQ X hr₀ hN hg
  have hU : MemLp U 2 volume := hU'.1
  have hUS : (∫ y, ‖U y‖ ^ 2) ≤ H ^ 2 := by
    have hC : 0 ≤ 12 * G + 147 * K := by positivity
    rw [show H ^ 2 = 12 * G + 147 * K from Real.sq_sqrt hC]
    have hgB' : (∑ j : Fin 2, ∑ i : Fin 3, ∫ y, ‖g (j, i) y‖ ^ 2) ≤ G := by
      rwa [Fintype.sum_prod_type] at hgB
    have h7 : 7 / r ≤ 7 := div_le_self (by norm_num) hr1
    have h' : (3 : ℝ) * (7 / r) ^ 2 * (∫ y, ‖W y‖ ^ 2) ≤ 147 * K := by
      calc
        _ ≤ 3 * 7 ^ 2 * K := by gcongr
        _ = _ := by norm_num
    exact hU'.2.trans (add_le_add (mul_le_mul_of_nonneg_left hgB' (by norm_num)) h')
  have hB (y : Config 2) : ‖Z y‖ ≤ Real.exp (-(b / 8) * r) * ‖U y‖ := by
    by_cases hy : y ∈ S
    · obtain ⟨j, hj⟩ := (show ∃ j : Fin 2, r / 2 < ‖pos y j‖ from hy)
      have hs : r / 2 ≤ roundLength y := hj.le.trans ((norm_pos_le y j).trans (norm_le_roundLength y))
      have hF : (b / 8) * r ≤ ionTailExponent b D y := by
        dsimp only [ionTailExponent]
        nlinarith only [mul_le_mul_of_nonneg_left hs hb.le, mul_le_mul_of_nonneg_left hR hb.le]
      rw [show Z y = A y • ion.ψ σ y from Set.indicator_of_mem hy _]
      change _ ≤ _ * ‖A y • (Real.exp (ionTailExponent b D y) • ion.ψ σ y)‖
      rw [smul_comm (A y)]
      rw [norm_smul (Real.exp _), Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by linarith only [hF]))
    · rw [show Z y = 0 from Set.indicator_of_notMem hy _, norm_zero]
      positivity
  have hZZ : (∫ y, ‖Z y‖ ^ 2) ≤ (Real.exp (-(b / 8) * r) * H) ^ 2 := by
    have h := integral_mono (hZ.integrable_norm_pow two_ne_zero)
      ((hU.integrable_norm_pow two_ne_zero).const_mul (Real.exp (-(b / 8) * r) ^ 2)) fun y => by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
    rw [integral_const_mul] at h
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hUS (sq_nonneg _))
  have h' := Real.sqrt_le_sqrt hZZ
  rw [Real.sqrt_sq (by dsimp [H]; positivity), mul_comm] at h'
  exact ⟨hZ, h'⟩

end MolecularGround.Fractional.ReciprocalCrossing
