module

public import MolecularGround.Analysis.OneElectronWeight

/-!
# The exponential rate is finite

A localized eigenvector does not admit every exponential weight (`finite_rate`). Otherwise the
weights `oneWeight j λ` with `λ → ∞` show that it vanishes outside a ball. For a function with
compact support and the weight `½ λ |x|²` the Hessian term dominates the attraction by the nuclei,
which is counted as a source. So the function is zero.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {mol : Molecule} {E : ℝ} {Ψ : Spins n → Config n → ℂ}

lemma oneWeight_le {j : Fin n} {lam : ℝ} (hl : 0 ≤ lam) (x : Config n) :
    oneWeight j lam x ≤ lam + lam * ‖x‖ := by
  have h1 : powerAt j (1 / 2) x ≤ 1 + ‖x‖ := by
    rw [powerAt, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_pos_le x j) 2
    nlinarith [norm_nonneg x]
  have h2 := (powerAt_pos j (1 / 4) x).le
  calc oneWeight j lam x ≤ lam * (1 + ‖x‖) := mul_le_mul_of_nonneg_left (by linarith) hl
    _ = _ := by ring

/-- An eigenvector that admits every exponential weight vanishes when electron `j` is far away. -/
lemma eq_zero_of_far (hD : WeightedIdentity) (h : IsLocalizedEigenvector mol E Ψ)
    (hall : ∀ (t : ℝ) σ, MemLp (fun x => Real.exp (t * ‖x‖) • Ψ σ x) 2 volume) (j : Fin n) :
    ∃ R, ∀ σ, ∀ᵐ x, R ≤ ‖pos x j‖ → Ψ σ x = 0 := by
  choose g hg using fun σ => (h.solution σ).exists_isH2Solution
  obtain ⟨R, C, lam₀, f₁, hlam₀, hb⟩ := exists_oneWeight_bound mol j
  refine ⟨R, ?_⟩
  set A : Config n → ℝ := fun x => if R ≤ ‖pos x j‖ then powerAt j (-3 / 4) x else 0 with hA
  set B : Config n → ℝ := fun x => C + ∑ a, mol.charge a * ‖pos x j - mol.position a‖⁻¹ ^ 2
    with hB
  have hA0 : ∀ x, 0 ≤ A x := fun x => by
    simp only [hA]
    split_ifs
    · exact (powerAt_pos j _ x).le
    · exact le_rfl
  have hA1 : ∀ x, A x ≤ 1 := fun x => by
    simp only [hA]
    split_ifs
    · exact (powerAt_le j (by norm_num) x).trans_eq (powerAt_zero j x)
    · exact zero_le_one
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have hAm : Measurable A := Measurable.ite
    (measurableSet_le measurable_const (posL j).continuous.norm.measurable)
    (contDiff_powerAt j _).continuous.measurable measurable_const
  have iA : ∀ σ, Integrable fun x => A x * ‖Ψ σ x‖ ^ 2 := fun σ =>
    (sq (hg σ).hasH1Gradient.memLp).bdd_mul hAm.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hA0 x)]; exact hA1 x)
  have iB : ∀ σ, Integrable fun x => B x * ‖Ψ σ x‖ ^ 2 := by
    intro σ
    have h1 : Integrable fun x => C * ‖Ψ σ x‖ ^ 2 + ∑ a, mol.charge a *
        ‖‖pos x j - mol.position a‖⁻¹ • Ψ σ x‖ ^ 2 :=
      ((sq (hg σ).hasH1Gradient.memLp).const_mul C).add (integrable_finsetSum _ fun a _ =>
        (sq ((hg σ).hasH1Gradient.hardy_nucleus j _).1).const_mul _)
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp only [hB, add_mul, Finset.sum_mul, norm_smul, mul_pow, norm_inv, norm_norm, mul_assoc]
  set a := ∑ σ, ∫ x, A x * ‖Ψ σ x‖ ^ 2 with ha
  set b := ∑ σ, ∫ x, B x * ‖Ψ σ x‖ ^ 2 with hb'
  -- The inequality for large `λ`.
  have key : ∀ lam, lam₀ ≤ lam → lam ^ 2 / 64 * a ≤ b := by
    intro lam hlam
    have hl : 0 < lam := hlam₀.trans_le hlam
    obtain ⟨M, hF⟩ := exists_isTameWeight_oneWeight j lam
    have hu : ∀ σ, MemLp (fun x => Real.exp (oneWeight j lam x) • Ψ σ x) 2 volume := by
      intro σ
      have h1 : Continuous fun x : Config n => Real.exp (oneWeight j lam x - lam * ‖x‖) :=
        Real.continuous_exp.comp (hF.smooth.continuous.sub (continuous_const.mul continuous_norm))
      refine (memLp_smul_of_bounded h1.aestronglyMeasurable (C := Real.exp lam) (fun x => ?_)
        (hall lam σ)).ae_eq (ae_of_all _ fun x => ?_)
      · rw [Real.abs_exp]
        exact Real.exp_le_exp.2 (by linarith [oneWeight_le (j := j) hl.le x])
      · simp only [smul_smul, ← Real.exp_add, sub_add_cancel]
    have h1 := weighted_inequality_sum hD h.antisymmetric hg hF hu
      fun i k x hik => pairPush_oneWeight_nonneg hl.le i k x hik
    have h2 : ∀ σ, Real.exp (lam * f₁) ^ 2 * (lam ^ 3 / 64 * (∫ x, A x * ‖Ψ σ x‖ ^ 2) -
        lam * ∫ x, B x * ‖Ψ σ x‖ ^ 2) ≤
        (∫ x, hessianForm (oneWeight j lam) x
          fun i => weightedGradient (oneWeight j lam) (Ψ σ) (g σ) i x) +
        ∫ x, (weightPotential (oneWeight j lam) x - nuclearForce mol (oneWeight j lam) x) *
          ‖Real.exp (oneWeight j lam x) • Ψ σ x‖ ^ 2 := by
      intro σ
      have h3 : 0 ≤ ∫ x, hessianForm (oneWeight j lam) x
          fun i => weightedGradient (oneWeight j lam) (Ψ σ) (g σ) i x :=
        integral_nonneg fun x => hessianForm_oneWeight_nonneg hl.le x _
      have hu1 := (weighted_inequality hD (hg σ) hF (hu σ)).1
      have i1 : Integrable fun x => (weightPotential (oneWeight j lam) x -
          nuclearForce mol (oneWeight j lam) x) *
            ‖Real.exp (oneWeight j lam x) • Ψ σ x‖ ^ 2 := by
        simp only [sub_mul]
        exact (hF.integrable_weightPotential (hu σ)).sub (hF.integrable_nuclearForce hu1)
      have i2 : Integrable fun x => lam ^ 3 / 64 * (A x * ‖Ψ σ x‖ ^ 2) -
          lam * (B x * ‖Ψ σ x‖ ^ 2) := ((iA σ).const_mul _).sub ((iB σ).const_mul _)
      have h4 : Real.exp (lam * f₁) ^ 2 * (lam ^ 3 / 64 * (∫ x, A x * ‖Ψ σ x‖ ^ 2) -
          lam * ∫ x, B x * ‖Ψ σ x‖ ^ 2) = ∫ x, Real.exp (lam * f₁) ^ 2 *
            (lam ^ 3 / 64 * (A x * ‖Ψ σ x‖ ^ 2) - lam * (B x * ‖Ψ σ x‖ ^ 2)) := by
        rw [integral_const_mul, integral_sub ((iA σ).const_mul _) ((iB σ).const_mul _),
          integral_const_mul, integral_const_mul]
      rw [h4]
      refine le_add_of_nonneg_of_le h3 (integral_mono (i2.const_mul _) i1 fun x => ?_)
      have h5 := mul_le_mul_of_nonneg_right (hb lam hlam x) (sq_nonneg ‖Ψ σ x‖)
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc _ = Real.exp (lam * f₁) ^ 2 * (lam ^ 3 / 64 * A x - lam * B x) * ‖Ψ σ x‖ ^ 2 := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h3 := (Finset.sum_le_sum fun σ _ => h2 σ).trans h1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← ha,
      ← hb'] at h3
    have h4 : lam ^ 3 / 64 * a - lam * b ≤ 0 := nonpos_of_mul_nonpos_right h3 (by positivity)
    have h5 : lam * (lam ^ 2 / 64 * a) ≤ lam * b := by linarith
    exact le_of_mul_le_mul_left h5 hl
  have hai : ∀ σ, 0 ≤ ∫ x, A x * ‖Ψ σ x‖ ^ 2 := fun σ =>
    integral_nonneg fun x => mul_nonneg (hA0 x) (sq_nonneg _)
  have ha0 : a ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 : Tendsto (fun lam : ℝ => lam ^ 2 / 64 * a) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)).atTop_mul_const hpos
    obtain ⟨lam, h2, h3⟩ := ((h1.eventually_gt_atTop b).and (eventually_ge_atTop lam₀)).exists
    exact absurd (key lam h3) (not_le.2 h2)
  intro σ
  have h1 : ∫ x, A x * ‖Ψ σ x‖ ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun σ => ∫ x, A x * ‖Ψ σ x‖ ^ 2)
      (fun σ _ => hai σ) (Finset.mem_univ σ)).trans ha0) (hai σ)
  have h2 := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (hA0 x) (sq_nonneg _)) (iA σ)).1 h1
  filter_upwards [h2] with x hx hR
  have h3 : A x = powerAt j (-3 / 4) x := ite_eq_left hR
  simpa [h3, (powerAt_pos j (-3 / 4) x).ne'] using hx

/-! ## Compact support -/

/-- Space without nuclei. -/
def Molecule.vacuum : Molecule where
  numNuclei := 0
  position := Fin.elim0
  charge := Fin.elim0
  position_injective a := a.elim0
  charge_pos a := a.elim0

/-- The weight `½ λ |x|²`. -/
def squareWeight (lam : ℝ) (x : Config n) : ℝ := lam / 2 * ‖x‖ ^ 2

lemma contDiff_squareWeight (lam : ℝ) : ContDiff ℝ ∞ (squareWeight lam : Config n → ℝ) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

lemma partialDeriv_squareWeight (lam : ℝ) (i : Fin n × Fin 3) :
    partialDeriv i (squareWeight lam) = fun x : Config n => lam * x i := by
  ext x
  have h1 : HasFDerivAt (squareWeight lam : Config n → ℝ)
      ((lam / 2) • (2 • (innerSL ℝ) x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2)
  rw [partialDeriv, h1.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

lemma hessian_squareWeight (lam : ℝ) (i k : Fin n × Fin 3) :
    hessian (squareWeight lam) i k = fun _ : Config n => if k = i then lam else 0 := by
  ext x
  have h1 : (fun x : Config n => lam * x k) =
      fun x => (lam • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
    ext x
    simp
  rw [hessian, partialDeriv_squareWeight, h1, partialDeriv, ContinuousLinearMap.fderiv]
  by_cases h : k = i <;> simp [h]

lemma laplacian_laplacian_squareWeight (lam : ℝ) (x : Config n) :
    Δ (Δ (squareWeight lam)) x = 0 := by
  have h1 : Δ (squareWeight lam : Config n → ℝ) = fun _ => ∑ _i : Fin n × Fin 3, lam := by
    ext x
    rw [laplacian_eq_sum_partialDeriv (contDiff_squareWeight lam)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun (hessian_squareWeight lam i i) x
    simpa [hessian] using this
  rw [h1, laplacian_eq_sum_partialDeriv contDiff_const]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : partialDeriv i (fun _ : Config n => ∑ _i : Fin n × Fin 3, lam) = fun _ => 0 := by
    ext x
    simp [partialDeriv]
  rw [h2]
  simp [partialDeriv]

/-- A continuous coefficient keeps a function with compact support in `L²`. -/
lemma memLp_smul_of_support {K : Set (Config n)} (hK : IsCompact K) {b : Config n → ℝ}
    (hb : Continuous b) {v : Config n → ℂ} (hv : MemLp v 2 volume) (h : ∀ x ∉ K, v x = 0) :
    MemLp (fun x => b x • v x) 2 volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine hv.of_le_mul (hb.aestronglyMeasurable.smul hv.aestronglyMeasurable) (c := C)
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  · simp [h x hx]

/-- The attraction by the nuclei is bounded by the gradient, with a constant that depends only on
the molecule and the number of electrons. -/
lemma exists_attraction_bound (mol : Molecule) (n : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (u : Config n → ℂ) (du : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u du →
      MemLp (fun x => (∑ j, mol.potential (pos x j)) • u x) 2 volume ∧
      ∫ x, ‖(∑ j, mol.potential (pos x j)) • u x‖ ^ 2 ≤ C * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
  let ι := Fin n × Fin mol.numNuclei
  set Z : ℝ := ∑ p : ι, mol.charge p.2 ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Z * ∑ _p : ι, 4, by positivity, fun u du h => ?_⟩
  have h1 := fun p : ι => h.hardy_nucleus p.1 (mol.position p.2)
  have e1 : ∀ x, (∑ j, mol.potential (pos x j)) • u x =
      ∑ p : ι, mol.charge p.2 • ‖pos x p.1 - mol.position p.2‖⁻¹ • u x := by
    intro x
    simp only [Molecule.potential, dist_eq_norm, div_eq_mul_inv, Fintype.sum_prod_type,
      Finset.sum_smul, smul_smul, ι]
  have h2 : MemLp (fun x => (∑ j, mol.potential (pos x j)) • u x) 2 volume := by
    simp only [e1]
    exact memLp_finsetSum _ fun p _ => (h1 p).1.const_smul (mol.charge p.2)
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  refine ⟨h2, ?_⟩
  calc _ ≤ ∫ x, Z * ∑ p : ι, ‖‖pos x p.1 - mol.position p.2‖⁻¹ • u x‖ ^ 2 := by
        refine integral_mono (sq h2)
          ((integrable_finsetSum _ fun p _ => sq (h1 p).1).const_mul Z) fun x => ?_
        simp only [e1]
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun p _ => ?_)) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _
            (fun p : ι => mol.charge p.2) fun p => ‖‖pos x p.1 - mol.position p.2‖⁻¹ • u x‖)
        rw [norm_smul, Real.norm_of_nonneg (mol.charge_pos _).le]
    _ = Z * ∑ p : ι, ∫ x, ‖‖pos x p.1 - mol.position p.2‖⁻¹ • u x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun p _ => sq (h1 p).1]
    _ ≤ Z * ∑ _p : ι, 4 * ∑ i, ∫ x, ‖du i x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => (h1 p).2) hZ0
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

lemma fderiv_coulombEnergy_squareWeight_nonpos {lam : ℝ} (hl : 0 ≤ lam) :
    ∀ᵐ x : Config n, fderiv ℝ Molecule.vacuum.coulombEnergy x (∇ (squareWeight lam) x) ≤ 0 := by
  filter_upwards [ae_fderiv_coulombEnergy Molecule.vacuum (squareWeight (n := n) lam)] with x hx
  rw [hx]
  have h1 : nuclearForce Molecule.vacuum (squareWeight lam) x = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => a.elim0
  have h2 : ∀ j, pos (∇ (squareWeight lam) x) j = lam • pos x j := by
    intro j
    ext a
    simp [pos, gradient_apply, partialDeriv_squareWeight]
  have h3 : 0 ≤ ∑ j, ∑ k, if j < k then pairForce (squareWeight lam) j k x else 0 := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · rw [pairForce, h2, h2, ← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
    · exact le_rfl
  linarith

/-- An eigenfunction that vanishes outside a ball is zero. -/
lemma eq_zero_of_bounded_support (hD : WeightedIdentity) (hn : 1 ≤ n) {w : Config n → ℂ}
    {g : Fin n × Fin 3 → Config n → ℂ} (h : IsH2Solution mol E w g) {R : ℝ}
    (hR : ∀ᵐ x, R ≤ ‖x‖ → w x = 0) : w =ᵐ[volume] 0 := by
  -- A representative with compact support.
  let β : ContDiffBump (0 : Config n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hβ : IsTest β := ⟨β.contDiff, β.hasCompactSupport⟩
  set v : Config n → ℂ := fun x => β x • w x with hv
  have hvw : v =ᵐ[volume] w := by
    filter_upwards [hR] with x hx
    by_cases h1 : R ≤ ‖x‖
    · simp [hv, hx h1]
    · have h2 : β x = 1 := β.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]
        linarith [le_abs_self R])
      simp [hv, h2]
  set dv : Fin n × Fin 3 → Config n → ℂ := fun i x => β x • g i x + partialDeriv i β x • w x
    with hdv
  set l : Config n → ℂ := fun x => (2 * (mol.coulombEnergy x - E)) • w x with hl
  have hvH : HasH2Laplacian v dv l := by
    refine ⟨(h.smul_test hβ).hasH1Gradient, h.memLp_laplacian, fun η hη => ?_⟩
    rw [← h.weak η hη]
    refine integral_congr_ae ?_
    filter_upwards [hvw] with x hx
    rw [hx]
  have hc : HasCompactSupport v := hβ.compact.smul_right
  set K := tsupport β with hK
  have hKc : IsCompact K := hβ.compact
  have hv0 : ∀ x ∉ K, v x = 0 := fun x hx => by
    simp [hv, image_eq_zero_of_notMem_tsupport hx]
  have hdv0 : ∀ i, ∀ x ∉ K, dv i x = 0 := fun i x hx => by
    have h1 := partialDeriv_eq_zero_of_notMem_tsupport hx i
    simp [hdv, h1, image_eq_zero_of_notMem_tsupport hx]
  -- The weight.
  obtain ⟨C, hC, hatt⟩ := exists_attraction_bound mol n
  set lam := C + 1 with hlam
  have hl0 : 0 < lam := by positivity
  set F : Config n → ℝ := squareWeight lam with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_squareWeight lam
  have hes : ContDiff ℝ ∞ fun x => Real.exp (F x) := Real.contDiff_exp.comp hFs
  set u : Config n → ℂ := fun x => Real.exp (F x) • v x with hu
  set du := weightedGradient F v dv with hdu
  have hF1 := fun i => (contDiff_partialDeriv hFs i).continuous
  have huH : HasH1Gradient u du := by
    refine ⟨memLp_smul_of_support hKc hes.continuous hvH.hasH1Gradient.memLp hv0, fun i => ?_, ?_⟩
    · have h1 := (memLp_smul_of_support hKc hes.continuous
        (hvH.hasH1Gradient.memLp_gradient i) (hdv0 i)).add (memLp_smul_of_support hKc
          (hes.continuous.mul (hF1 i)) hvH.hasH1Gradient.memLp hv0)
      refine h1.ae_eq (ae_of_all _ fun x => ?_)
      simp only [hdu, weightedGradient, Pi.add_apply, Pi.mul_apply]
      module
    · have h1 := hvH.hasH1Gradient.weak_smul hes
      refine fun η hη i => (h1 η hη i).trans ?_
      congr 2
      ext x
      have h2 := partialDeriv_exp (hFs.differentiable (by simp) x) i
      simp only [hdu, weightedGradient, h2]
      module
  have hu0 : ∀ x ∉ K, u x = 0 := fun x hx => by simp [hu, hv0 x hx]
  have hdu0 : ∀ i, ∀ x ∉ K, du i x = 0 := fun i x hx => by
    simp [hdu, weightedGradient, hv0 x hx, hdv0 i x hx]
  set a := weightedDrift F v dv with ha
  have haL : MemLp a 2 volume := by
    have h1 := (memLp_finsetSum Finset.univ fun i _ => memLp_smul_of_support hKc (hF1 i)
      (huH.memLp_gradient i) (hdu0 i)).add (memLp_smul_of_support hKc
        (continuous_const.mul (contDiff_laplacian hFs).continuous) huH.memLp hu0 (b :=
          fun x => 1 / 2 * Δ F x))
    refine h1.ae_eq (ae_of_all _ fun x => ?_)
    simp only [ha, weightedDrift, Pi.add_apply, hdu, hu]
    module
  obtain ⟨hVu, hVub⟩ := hatt u du huH
  -- The identity without nuclei.
  obtain ⟨-, h1⟩ := hD Molecule.vacuum n E F v l dv hFs hvH hc
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have h2 : ∫ x, (inner ℂ (Real.exp (F x) • Molecule.vacuum.shifted E v l x) (a x)).re =
      ∫ x, ⟪(∑ j, mol.potential (pos x j)) • u x, a x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hvw] with x hx
    rw [re_inner_eq]
    congr 1
    have h3 : (Molecule.vacuum.coulombEnergy x : ℝ) =
        mol.coulombEnergy x + ∑ j, mol.potential (pos x j) := by
      have h4 : ∀ y, Molecule.vacuum.potential y = 0 := fun y =>
        Finset.sum_eq_zero fun a _ => a.elim0
      simp only [Molecule.coulombEnergy, h4]
      simp
    simp only [Molecule.shifted, hl, ← hx, h3, hu]
    module
  have h3 : 2 * (∫ x, ⟪(∑ j, mol.potential (pos x j)) • u x, a x⟫_ℝ) - 2 * ∫ x, ‖a x‖ ^ 2 ≤
      1 / 2 * ∫ x, ‖(∑ j, mol.potential (pos x j)) • u x‖ ^ 2 := by
    have i2 := integrable_inner_of_memLp hVu haL
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i2.const_mul 2) ((sq haL).const_mul 2)]
    refine integral_mono ((i2.const_mul 2).sub ((sq haL).const_mul 2)) ((sq hVu).const_mul _)
      fun x => ?_
    simp only
    nlinarith [real_inner_le_norm ((∑ j, mol.potential (pos x j)) • u x) (a x),
      sq_nonneg (‖(∑ j, mol.potential (pos x j)) • u x‖ - 2 * ‖a x‖)]
  have h4 : ∫ x, (∑ i, ∑ j, hessian F i j x * (inner ℂ (du i x) (du j x)).re) =
      lam * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => sq (huH.memLp_gradient i), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF, hessian_squareWeight, re_inner_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h5 : 0 ≤ ∫ x, (∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x -
      1 / 4 * Δ (Δ F) x) * ‖Real.exp (F x) • v x‖ ^ 2 := by
    refine integral_nonneg fun x => mul_nonneg ?_ (sq_nonneg _)
    simp only [hF, hessian_squareWeight, laplacian_laplacian_squareWeight, mul_zero, sub_zero]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp only [ite_true, mul_assoc]
    exact mul_nonneg hl0.le (mul_self_nonneg _)
  have h6 : ∫ x, fderiv ℝ Molecule.vacuum.coulombEnergy x (∇ F x) *
      ‖Real.exp (F x) • v x‖ ^ 2 ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [fderiv_coulombEnergy_squareWeight_nonpos (n := n) hl0.le] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _)
  rw [h2, h4] at h1
  -- So the gradient is zero, and Hardy's inequality gives the claim.
  set T := ∑ i, ∫ x, ‖du i x‖ ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have h7 : T ≤ 0 := by nlinarith
  obtain ⟨h8, h9⟩ := huH.hardy_nucleus (⟨0, hn⟩ : Fin n) 0
  have h10 : ∫ x, ‖‖pos x (⟨0, hn⟩ : Fin n) - 0‖⁻¹ • u x‖ ^ 2 = 0 :=
    le_antisymm (h9.trans (by linarith)) (integral_nonneg fun x => sq_nonneg _)
  have h11 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (sq h8)).1 h10
  filter_upwards [h11, hvw, (isRelative_posL (⟨0, hn⟩ : Fin n)).ae_ne 0] with x hx1 hx2 hx3
  have h12 : ‖pos x (⟨0, hn⟩ : Fin n) - 0‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hx3)
  have h13 : u x = 0 := by
    have := pow_eq_zero_iff two_ne_zero |>.1 hx1
    exact (smul_eq_zero.1 (norm_eq_zero.1 this)).resolve_left h12
  rw [← hx2]
  exact (smul_eq_zero.1 h13).resolve_left (Real.exp_pos _).ne'

/-- **The exponential rate is finite.** A localized eigenvector does not admit every exponential
weight. -/
theorem finite_rate (hD : WeightedIdentity) (hn : 1 ≤ n) (h : IsLocalizedEigenvector mol E Ψ) :
    ∃ (t : ℝ) (σ : Spins n), ¬ MemLp (fun x => Real.exp (t * ‖x‖) • Ψ σ x) 2 volume := by
  by_contra hall
  push Not at hall
  choose R hR using eq_zero_of_far hD h hall
  obtain ⟨σ, hσ⟩ := h.ne_zero
  obtain ⟨g, hg⟩ := (h.solution σ).exists_isH2Solution
  refine hσ (eq_zero_of_bounded_support hD hn hg (R := ∑ j, |R j|) ?_)
  filter_upwards [ae_all_iff.2 fun j => hR j σ] with x hx hxR
  by_contra h0
  have h1 : ∀ j, ‖pos x j‖ < |R j| := fun j => by
    by_contra h2
    push Not at h2
    exact h0 (hx j ((le_abs_self _).trans h2))
  have h2 : ‖x‖ ≤ ∑ j, ‖pos x j‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ => norm_nonneg _, ?_⟩
    have h3 : ∀ j, ∑ a, ‖x (j, a)‖ ^ 2 = ‖pos x j‖ ^ 2 := fun j => by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    simp only [h3]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
  have h3 : ∑ j, ‖pos x j‖ < ∑ j, |R j| :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ => h1 j
  linarith

end MolecularGround
