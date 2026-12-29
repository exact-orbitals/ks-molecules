module

public import MolecularGround.Fractional.TrimerUniformIonTail
public import MolecularGround.Analysis.ExteriorEstimate

/-! Displaced tails for the exact low ionic eigenstates, including excited states. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem weighted_eigen_form {mol : Molecule} {n : ℕ} {E : ℝ}
    {ψ : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : IsH2Solution mol E ψ g) {a : Config n → ℝ} (ha : IsBoundedSmooth a) :
    energyForm mol (fun x => a x • ψ x) (mulGradient a ψ g) =
      E * (∫ x, ‖a x • ψ x‖ ^ 2) +
        (1 / 2) * ∑ q, ∫ x, ‖partialDeriv q a x • ψ x‖ ^ 2 := by
  let l := fun x => (2 * (mol.coulombEnergy x - E)) • ψ x
  have hh : HasH2Laplacian ψ g l := h
  have hW := hh.hasH1Gradient.mul ha
  have hS := hh.sum_integral_sq_mulGradient ha
  have hI : (∫ x, ⟪a x • l x, a x • ψ x⟫_ℝ) =
      2 * ((∫ x, mol.coulombEnergy x * ‖a x • ψ x‖ ^ 2) -
        E * ∫ x, ‖a x • ψ x‖ ^ 2) := by
    have h1 := hW.integrable_coulomb mol
    have h2 := hW.integrable_sq.const_mul E
    rw [← integral_const_mul E, ← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [l]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hI] at hS
  unfold energyForm
  rw [integral_add hW.integrable_kinetic (hW.integrable_coulomb mol), integral_const_mul,
    integral_finsetSum _ fun _ _ => hW.integrable_gradient_sq _]
  linarith only [hS]

private theorem weighted_spectatorDerivative_bound {n : ℕ} {b L : ℝ}
    (hL : 0 < L) (j : Fin n) (ψ : Config n → ℂ) (hψ : MemLp ψ 2 volume)
    (hb : 0 ≤ b) :
    (∑ q : Fin n × Fin 3, ∫ x, ‖partialDeriv q (tailWeight b L j) x • ψ x‖ ^ 2) ≤
      3 * b ^ 2 * ∫ x, ‖tailWeight b L j x • ψ x‖ ^ 2 := by
  have ha : IsBoundedSmooth (tailWeight b L j : Config n → ℝ) := by
    simpa only [one_mul] using isBoundedSmooth_tailWeight hb hL j 1
  have hi := fun q => (ha.memLp_deriv hψ q).integrable_norm_pow two_ne_zero
  have hw := (ha.memLp hψ).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ fun q _ => hi q, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun q _ => hi q) (hw.const_mul _) fun x => ?_
  have hPt (q : Fin n × Fin 3) :
      ‖partialDeriv q (tailWeight b L j) x • ψ x‖ ^ 2 ≤
        if q.1 = j then b ^ 2 * ‖tailWeight b L j x • ψ x‖ ^ 2 else 0 := by
    have h := mul_le_mul_of_nonneg_right (sq_partialDeriv_tailWeight_le (r := b) hL j q x)
      (sq_nonneg ‖ψ x‖)
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    split_ifs at h ⊢ <;> nlinarith only [h]
  refine (Finset.sum_le_sum fun q _ => hPt q).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq', nsmul_eq_mul]
  ring

private theorem eigen_tailWeight_bound {mol : Molecule} {n : ℕ} {E δ : ℝ}
    (s : State mol (n+1)) (hNorm : s.normSq = 1)
    (hEigen : ∀ σ, IsH2Solution mol E (s.ψ σ) (s.grad σ))
    (hδ : 0 < δ) (hGap : ((E + δ : ℝ) : EReal) ≤ groundEnergy mol n)
    (j : Fin (n+1)) {L : ℝ} (hL : 0 < L) :
    let b := Real.sqrt (δ / 12)
    let R := ionThresholdRadius mol (δ / 4)
    let C := ∑ a, mol.charge a ^ 2 / (4 * ((1/2 : ℝ) / (4 * (mol.numNuclei + 1))))
    let B := Real.exp (b * (1 + |R|))
    (∑ σ, ∫ x, ‖tailWeight b L j x • s.ψ σ x‖ ^ 2) ≤ (2 / δ) * C * B ^ 2 := by
  intro b R C B
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b ^ 2 = δ / 12 := Real.sq_sqrt (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let a := tailWeight b L j
  have ha : IsBoundedSmooth a := by
    simpa only [one_mul] using isBoundedSmooth_tailWeight hb hL j 1
  let N := ∑ σ, ∫ x, ‖a x • s.ψ σ x‖ ^ 2
  let J := ∑ σ, ∫ x, if ‖pos x j‖ < R then ‖a x • s.ψ σ x‖ ^ 2 else 0
  have hT := threshold_bound_on_radius mol (η := δ / 4) (by positivity) hGap s j
    (tailWeight b L 0) (contDiff_tailWeight hL 0) a ha
    (fun x => by simp only [a, tailWeight, powerAt, Division.pos_leaving, oneLeaves_inl])
  change (E + δ - δ / 4) * N ≤
    (∑ σ, energyForm mol (fun x => a x • s.ψ σ x) (mulGradient a (s.ψ σ) (s.grad σ))) +
       C * J at hT
  have hE :
      (∑ σ, energyForm mol (fun x => a x • s.ψ σ x) (mulGradient a (s.ψ σ) (s.grad σ))) ≤
        (E + (3 / 2) * b ^ 2) * N := by
    dsimp only [N]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [weighted_eigen_form (hEigen σ) ha]
    have hw := weighted_spectatorDerivative_bound hL j (s.ψ σ) (s.hasH1Gradient σ).memLp hb
    change (∑ q, ∫ x, ‖partialDeriv q a x • s.ψ σ x‖ ^ 2) ≤
      3 * b ^ 2 * ∫ x, ‖a x • s.ψ σ x‖ ^ 2 at hw
    linarith only [hw]
  have hJ : J ≤ B ^ 2 * s.normSq := by
    rw [State.normSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun x => by dsimp only; split_ifs <;> positivity
    · exact ((s.hasH1Gradient σ).integrable_sq).const_mul _
    · refine ae_of_all _ fun x => ?_
      dsimp only
      split_ifs with hR
      · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [a, tailWeight]; positivity)
          ?_ 2) (sq_nonneg _)
        exact (tailWeight_le_exp hb hL j x).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by linarith only [hR, le_abs_self R]) hb))
      · positivity
  rw [hNorm, mul_one] at hJ
  have hCN := mul_le_mul_of_nonneg_left hJ hC
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hFinal : δ / 2 * N ≤ C * B ^ 2 := by
    rw [hb₂] at hE
    nlinarith only [hT, hE, hCN, mul_nonneg hδ.le hN0]
  have h := mul_le_mul_of_nonneg_left hFinal (show 0 ≤ 2 / δ by positivity)
  rw [show 2 / δ * (δ / 2 * N) = N by field_simp [hδ.ne']] at h
  simpa only [mul_assoc] using h

/-- The exact same displaced-coordinate tail estimate holds for a normalized
eigenstate with a fixed gap below the preceding sector. Its energy need not
be the ground energy of its own sector. -/
theorem state_eigenDisplacedTail_of_gap {mol : Molecule} {n : ℕ}
    (s : State mol (n + 1)) (hNorm : s.normSq = 1) {E δ : ℝ}
    (hEigen : ∀ σ, IsH2Solution mol E (s.ψ σ) (s.grad σ)) (hδ : 0 < δ)
    (hGap : ((E + δ : ℝ) : EReal) ≤ groundEnergy mol n)
    (j : Fin (n + 1)) (σ : Spins (n + 1)) :
    let b := Real.sqrt (δ / 12)
    let R := ionThresholdRadius mol (δ / 4)
    let C := ∑ a, mol.charge a ^ 2 / (4 * ((1/2 : ℝ) / (4 * (mol.numNuclei + 1))))
    let f := fun x => Real.exp (b * (powerAt j (1 / 2) x - (1 + |R|))) • s.ψ σ x
    MemLp f 2 volume ∧ (∫ x, ‖f x‖ ^ 2) ≤ (2 / δ) * C := by
  intro b R C f
  let B := Real.exp (b * (1 + |R|))
  have hB : 0 < B := Real.exp_pos _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hPos (k : ℕ) : (0 : ℝ) < k + 1 := by positivity
  refine memLp_of_tendsto
    (u := fun (k : ℕ) x => (B⁻¹ * tailWeight b (k + 1) j x) • s.ψ σ x)
    (fun k => (isBoundedSmooth_tailWeight hb (hPos k) j B⁻¹).memLp (s.hasH1Gradient σ).memLp)
    (ae_of_all _ fun x => ?_) (fun k => ?_)
  · let t := powerAt j (1 / 2) x
    have hT : Tendsto (fun k : ℕ => t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹) atTop (𝓝 t) := by
      have h₀ : Tendsto (fun k : ℕ => t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹) atTop
          (𝓝 (t - t ^ 2 * 0)) := by
        refine tendsto_const_nhds.sub (Tendsto.const_mul _ (tendsto_inv_atTop_zero.comp ?_))
        exact tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      rwa [mul_zero, sub_zero] at h₀
    have h := (Real.continuous_exp.tendsto _).comp (Tendsto.const_mul b hT)
    have LL := Tendsto.smul_const (Tendsto.const_mul B⁻¹ h) (s.ψ σ x)
    have hf : B⁻¹ * Real.exp (b * t) = Real.exp (b * (t - (1 + |R|))) := by
      dsimp [B]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hf] at LL
    refine LL.congr fun k => ?_
    unfold tailWeight
    change (B⁻¹ * Real.exp (b * (t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹))) • s.ψ σ x =
      (B⁻¹ * Real.exp (b * ((k + 1 : ℝ) * t / ((k + 1 : ℝ) + t)))) • s.ψ σ x
    congr 3
    have ht : 0 < t := powerAt_pos _ _ _
    field_simp [show 0 < (k + 1 : ℝ) + t from add_pos (hPos k) ht, ne_of_gt]
    ring
  · have hK := eigen_tailWeight_bound s hNorm hEigen hδ hGap j (hPos k)
    change (∑ τ, ∫ x, ‖tailWeight b (k + 1) j x • s.ψ τ x‖ ^ 2) ≤ (2 / δ) * C * B ^ 2 at hK
    have hj := (Finset.single_le_sum
      (f := fun τ => ∫ x, ‖tailWeight b (k + 1) j x • s.ψ τ x‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ σ)).trans hK
    simp only [mul_smul, norm_smul (B⁻¹), Real.norm_eq_abs, abs_inv, abs_of_pos hB,
      mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hj (sq_nonneg _)).trans_eq ?_
    field_simp [hB.ne', hδ.ne']


/-- All normalized exact ionic eigenstates below -7/8 have uniform
displaced exponential bounds for large equilateral separations. -/
theorem equilateralIonEigen_uniform_displacedTail :
    ∃ D₀ b K : ℝ, 1 ≤ D₀ ∧ 0 < b ∧ 0 ≤ K ∧ ∀ D ≥ D₀,
      ∀ (g : EquilateralTrimer D), (∀ a, ‖g.position a‖ ≤ D) →
      ∀ (ion : State g.molecule 2) (E : ℝ), E ≤ -7/8 → ion.normSq = 1 →
      (∀ σ, IsH2Solution g.molecule E (ion.ψ σ) (ion.grad σ)) → ∀ j σ,
      let f := fun x => Real.exp (b * (powerAt j (1 / 2) x - (3 * D + 193))) • ion.ψ σ x
      MemLp f 2 volume ∧ (∫ x, ‖f x‖ ^ 2) ≤ K := by
  obtain ⟨D₁, _, hLow⟩ := Trimer.one_electron_lower (ε := 1) (by norm_num)
  let b := Real.sqrt (1 / 48)
  refine ⟨max 24 D₁, b, 192, (by norm_num : (1 : ℝ) ≤ 24).trans (le_max_left _ _),
    Real.sqrt_pos.2 (by norm_num), by norm_num, fun D hD g hPos ion E hE hNorm hEigen j σ => ?_⟩
  have hL := hLow D ((le_max_right _ _).trans hD) g
  have hD24 : (24 : ℝ) ≤ D := (le_max_left _ _).trans hD
  have hDpos : 0 < D := (by norm_num : (0 : ℝ) < 24).trans_le hD24
  have hInv : 1 / D ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) hD24
  have hGap : ((E + 1/4 : ℝ) : EReal) ≤ groundEnergy g.molecule 1 := by
    refine (EReal.coe_le_coe_iff.mpr ?_).trans hL
    rw [show (2 : ℝ) / D = 2 * (1 / D) by ring]
    linarith only [hE, hInv]
  have hCard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hCast : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by exact_mod_cast hCard
  let R := ionThresholdRadius g.molecule (1 / 16)
  have hRadius : R = (∑ a, ‖g.position a‖) + 192 := by
    simp only [R, ionThresholdRadius, EquilateralTrimer.molecule, Finset.sum_add_distrib]
    norm_num [Finset.sum_const]
    change (∑ x : Fin 3, ‖g.position x‖) + ((Finset.univ : Finset (Fin 3)).card : ℝ) * 64 =
      (∑ x : Fin 3, ‖g.position x‖) + 192
    rw [hCast]
    norm_num
  have hR0 : 0 ≤ R := by rw [hRadius]; positivity
  have hR : 1 + |R| ≤ 3 * D + 193 := by
    have hSum : (∑ a, ‖g.position a‖) ≤ 3 * D := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum
        (s := (Finset.univ : Finset (Fin 3))) (f := fun a => ‖g.position a‖)
        (g := fun _ => D) (fun a _ => hPos a)
    rw [abs_of_nonneg hR0, hRadius]
    linarith
  let f := fun x => Real.exp (b * (powerAt j (1 / 2) x - (1 + |R|))) • ion.ψ σ x
  obtain ⟨hf, hF⟩ := state_eigenDisplacedTail_of_gap ion hNorm hEigen (δ := 1 / 4) (by norm_num) hGap j σ
  have hf' : MemLp f 2 volume := by
    simpa only [f, b, R, show (1 / 4 : ℝ) / 12 = 1 / 48 by norm_num,
      show (1 / 4 : ℝ) / 4 = 1 / 16 by norm_num] using hf
  have hF' : (∫ x, ‖f x‖ ^ 2) ≤ 192 := by
    convert hF using 1
    · norm_num [f, b, R]
    · simp only [EquilateralTrimer.molecule]
      norm_num [Finset.sum_const]
      change (192 : ℝ) = 8 * (((Finset.univ : Finset (Fin 3)).card : ℝ) * 8)
      rw [hCast]
      norm_num
  let v := fun x => Real.exp (b * (powerAt j (1 / 2) x - (3 * D + 193))) • ion.ψ σ x
  have hDom (x : Config 2) : ‖v x‖ ≤ ‖f x‖ := by
    simp only [v, f, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
  have hV : MemLp v 2 volume := hf'.mono
    ((Real.continuous_exp.comp
      (continuous_const.mul ((contDiff_powerAt j _).continuous.sub continuous_const))).aestronglyMeasurable.smul
      (ion.hasH1Gradient σ).memLp.aestronglyMeasurable) (ae_of_all _ hDom)
  exact ⟨hV, (integral_mono (hV.integrable_norm_pow two_ne_zero)
    (hf'.integrable_norm_pow two_ne_zero) fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (hDom x) 2).trans hF'⟩

/-- The centered equilateral ion's first coordinate moments in L² grow
at most linearly in the separation, uniformly throughout the stated low-energy band. -/
theorem equilateralIonEigen_uniform_firstMoment :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧ ∀ D ≥ D₀, ∀ (g : EquilateralTrimer D),
      (∀ a, ‖g.position a‖ ≤ D) → ∀ (ion : State g.molecule 2) (E : ℝ),
      E ≤ -7/8 → ion.normSq = 1 →
      (∀ σ, IsH2Solution g.molecule E (ion.ψ σ) (ion.grad σ)) → ∀ j σ,
      let u := fun x => ‖pos x j‖ • ion.ψ σ x
      MemLp u 2 volume ∧ (∫ x, ‖u x‖ ^ 2) ≤ C * D ^ 2 := by
  obtain ⟨D₀, b, K, hD₀, hb, hK, hT⟩ := equilateralIonEigen_uniform_displacedTail
  refine ⟨D₀, 2 * (196 ^ 2 + b⁻¹ ^ 2 * K), hD₀, by positivity,
    fun D hD g hNuc ion E hE hNorm hEigen j σ => ?_⟩
  have hD₁ : 1 ≤ D := hD₀.trans hD
  let T := 3 * D + 193
  let v := fun x : Config 2 => Real.exp (b * (powerAt j (1 / 2) x - T)) • ion.ψ σ x
  let u := fun x : Config 2 => ‖pos x j‖ • ion.ψ σ x
  let S := fun x : Config 2 => T * ‖ion.ψ σ x‖ + b⁻¹ * ‖v x‖
  obtain ⟨hv, hV⟩ := hT D hD g hNuc ion E hE hNorm hEigen j σ
  have hψ := (ion.hasH1Gradient σ).memLp
  have hS : MemLp S 2 volume := (hψ.norm.const_mul T).add (hv.norm.const_mul b⁻¹)
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  have hDom (x : Config 2) : ‖u x‖ ≤ S x := by
    have hExp := Real.add_one_le_exp (b * (powerAt j (1 / 2) x - T))
    have hp : ‖pos x j‖ ≤ T + b⁻¹ * Real.exp (b * (powerAt j (1 / 2) x - T)) := by
      refine (norm_pos_le_half x j).trans ?_
      have h := (le_div_iff₀ hb).mpr
        (show (powerAt j (1 / 2) x - T) * b ≤ Real.exp (b * (powerAt j (1 / 2) x - T))
          by nlinarith only [hExp])
      rw [div_eq_inv_mul (Real.exp (b * (powerAt j (1 / 2) x - T))) b] at h
      linarith only [h]
    simp only [S, u, v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (pos x j)),
      Real.abs_exp]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (by ring)
  have hu : MemLp u 2 volume := hS.mono
    ((continuous_pos j).norm.aestronglyMeasurable.smul hψ.aestronglyMeasurable)
    (ae_of_all _ fun x => (hDom x).trans (Real.le_norm_self _))
  have hψ₁ : (∫ x, ‖ion.ψ σ x‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ ion.normSq := Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ σ)
      _ = _ := hNorm
  have hSsq : (∫ x, ‖u x‖ ^ 2) ≤
      2 * (T ^ 2 * (∫ x, ‖ion.ψ σ x‖ ^ 2) + b⁻¹ ^ 2 * ∫ x, ‖v x‖ ^ 2) := by
    have h1 := (hψ.integrable_norm_pow two_ne_zero).const_mul (T ^ 2)
    have h2 := (hv.integrable_norm_pow two_ne_zero).const_mul (b⁻¹ ^ 2)
    have h := integral_mono (hu.integrable_norm_pow two_ne_zero)
      ((h1.add h2).const_mul 2) fun x => by
        have hx := pow_le_pow_left₀ (norm_nonneg _) (hDom x) 2
        exact hx.trans (by
          simp only [S, Pi.add_apply]
          nlinarith only [sq_nonneg (T * ‖ion.ψ σ x‖ - b⁻¹ * ‖v x‖)])
    simpa only [integral_const_mul, integral_add h1 h2, Pi.add_apply] using h
  refine ⟨hu, hSsq.trans ?_⟩
  have hTD : T ≤ 196 * D := by dsimp [T]; linarith
  have hTS := pow_le_pow_left₀ hT0 hTD 2
  have hK' : K ≤ K * D ^ 2 := by
    exact le_mul_of_one_le_right hK (one_le_pow₀ hD₁)
  have hBound : 2 * (T ^ 2 * (∫ x, ‖ion.ψ σ x‖ ^ 2) + b⁻¹ ^ 2 * ∫ x, ‖v x‖ ^ 2) ≤
      2 * ((196 * D) ^ 2 * 1 + b⁻¹ ^ 2 * (K * D ^ 2)) := by
    gcongr
    exact hV.trans hK'
  exact hBound.trans_eq (by ring)

end MolecularGround.Fractional.ReciprocalCrossing
