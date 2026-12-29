module

public import MolecularGround.Fractional.SectorCompactCore
public import MolecularGround.FormalSolutions

/-! Signed Coulomb energy estimates for adding one electron in an exterior shell. -/

open MeasureTheory Equiv
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The exact change in the Coulomb energy when the tagged electron is added. -/
lemma coulombEnergy_sub_staying_one {n : ℕ} (mol : Molecule)
    (j : Fin (n + 1)) (x : Config (n + 1)) :
    mol.coulombEnergy x - mol.coulombEnergy ((oneLeaves j).staying x) =
      (∑ i : Fin n, 1 / dist (pos x j) (pos ((oneLeaves j).staying x) i)) -
        mol.potential (pos x j) := by
  have h := coulombEnergy_sub_staying mol (oneLeaves j) x
  let r (i : Fin n) := 1 / dist (pos x j) (pos ((oneLeaves j).staying x) i)
  have he : ∀ i : Fin n, pos x ((oneLeaves j) (.inr i)) = pos ((oneLeaves j).staying x) i :=
    fun i => ((oneLeaves j).pos_staying x i).symm
  simp only [oneLeaves_inl, he, (oneLeaves j).pos_leaving, Fin.sum_univ_one,
    ↓reduceIte, zero_add, dist_comm _ (pos x j)] at h
  change mol.coulombEnergy x - _ = -mol.potential (pos x j) +
    1 / 2 * ((∑ i, r i) + ∑ i, r i) at h
  change _ = (∑ i, r i) - mol.potential (pos x j)
  linarith

/-- Lower bound on the nuclear attraction throughout a separated exterior shell. -/
lemma totalCharge_div_le_potential_shell {mol : Molecule} {y : R3} {a S : ℝ}
    (ha : ∀ i, ‖mol.position i‖ ≤ a) (hlo : a < ‖y‖) (hhi : ‖y‖ ≤ S) :
    mol.totalCharge / (S + a) ≤ mol.potential y := by
  rw [Molecule.totalCharge, Finset.sum_div, Molecule.potential]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := ha i
  have hlo' : 0 < dist y (mol.position i) := by
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le y (mol.position i)]
  have hhi' : dist y (mol.position i) ≤ S + a := by
    rw [dist_eq_norm]
    linarith [norm_sub_le y (mol.position i)]
  exact div_le_div_of_nonneg_left (mol.charge_pos i).le hlo' hhi'

/-- On a shell with inner radius `R` and outer radius `S`, the intercluster
repulsion is at most `n / (R - A)` and the nuclear attraction is at least
`Z / (S + a)`, where `A` and `a` bound the interior electrons and nuclei. -/
lemma coulombEnergy_sub_staying_le_shell {mol : Molecule} {n : ℕ}
    (j : Fin (n + 1)) (x : Config (n + 1)) {A a R S : ℝ}
    (hAR : A < R) (haR : a < R) (ha : ∀ i, ‖mol.position i‖ ≤ a)
    (hcore : ∀ i, ‖pos ((oneLeaves j).staying x) i‖ ≤ A)
    (hR : R ≤ ‖pos x j‖) (hS : ‖pos x j‖ ≤ S) :
    mol.coulombEnergy x - mol.coulombEnergy ((oneLeaves j).staying x) ≤
      (n : ℝ) / (R - A) - mol.totalCharge / (S + a) := by
  rw [coulombEnergy_sub_staying_one]
  refine sub_le_sub ?_ (totalCharge_div_le_potential_shell ha (haR.trans_le hR) hS)
  calc
    _ ≤ ∑ _ : Fin n, 1 / (R - A) := by
      refine Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (sub_pos.mpr hAR) ?_
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le (pos x j) (pos ((oneLeaves j).staying x) i), hcore i]
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- A positive excess of nuclear charge fixes a shell width and a strictly
negative coefficient for the exterior interaction, both independent of its radius. -/
lemma exists_charged_shell_coefficients {Z N : ℝ} (hN : 0 ≤ N) (h : N < Z) :
    ∃ δ κ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < κ ∧
      N / (1 - δ) - Z / (1 + 2 * δ) = -κ := by
  have hZ : 0 < Z := hN.trans_lt h
  let d := 4 * (Z + N + 1)
  have hd : 0 < d := by positivity
  let δ := (Z - N) / d
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) hd
  have hδ' : δ < 1 / 4 := by
    rw [show δ = (Z - N) / d from rfl, div_lt_iff₀ hd]
    dsimp only [d]
    linarith
  have hδ1 : δ < 1 := hδ'.trans (by norm_num)
  have hmul : δ * d = Z - N := div_mul_cancel₀ _ hd.ne'
  have hsmall : δ * (2 * (Z + 2 * N)) ≤ Z - N := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith) hδ.le
  have hneg : N / (1 - δ) < Z / (1 + 2 * δ) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hδ1) (by positivity)]
    nlinarith [hsmall]
  exact ⟨δ, Z / (1 + 2 * δ) - N / (1 - δ), hδ, hδ1, sub_pos.mpr hneg, by ring⟩

/-- With the core and nuclei inside radius `δR` and the exterior electron
in the proportional shell, the gain in Coulomb energy is at least `κ / R`. -/
theorem coulombEnergy_sub_staying_le_chargedShell {mol : Molecule} {n : ℕ}
    (j : Fin (n + 1)) (x : Config (n + 1)) {δ κ R : ℝ}
    (hδ1 : δ < 1) (hR : 0 < R)
    (hκ : (n : ℝ) / (1 - δ) - mol.totalCharge / (1 + 2 * δ) = -κ)
    (ha : ∀ i, ‖mol.position i‖ ≤ δ * R)
    (hcore : ∀ i, ‖pos ((oneLeaves j).staying x) i‖ ≤ δ * R)
    (hlo : R ≤ ‖pos x j‖) (hhi : ‖pos x j‖ ≤ (1 + δ) * R) :
    mol.coulombEnergy x - mol.coulombEnergy ((oneLeaves j).staying x) ≤ -κ / R := by
  have hsep : δ * R < R := by nlinarith [mul_pos (sub_pos.mpr hδ1) hR]
  refine (coulombEnergy_sub_staying_le_shell j x hsep hsep ha hcore hlo hhi).trans_eq ?_
  rw [show R - δ * R = (1 - δ) * R by ring,
    show (1 + δ) * R + δ * R = (1 + 2 * δ) * R by ring,
    ← div_div, ← div_div, ← sub_div, hκ]


/-- A normalized orbital supported in a shell of fixed relative width has
kinetic energy exactly proportional to the reciprocal squared radius. -/
theorem exists_normalized_shellOrbital {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ R > 0, ∃ w : Config 1 → ℝ, IsTest w ∧
      (∫ X, w X ^ 2) = 1 ∧
      (1 / 2 * ∑ p, ∫ X, partialDeriv p w X ^ 2) = C / R ^ 2 ∧
      ∀ X, w X ≠ 0 → R ≤ ‖pos X 0‖ ∧ ‖pos X 0‖ ≤ (1 + δ) * R := by
  obtain ⟨b, hb, hbNorm, _, _⟩ := exists_diffuseExteriorOrbital 0 1 one_pos
  obtain ⟨B, hB⟩ := hb.compact.isCompact.isBounded.exists_norm_le
  let q := 2 * max B 1 / δ
  have hq : 0 < q := by
    have hz := le_max_right B 1
    positivity
  let K := 1 / 2 * ∑ p, ∫ X, partialDeriv p b X ^ 2
  have hK : 0 ≤ K := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  refine ⟨q ^ 2 * K, by positivity, fun R hR => ?_⟩
  let a := q / R
  have ha : 0 < a := div_pos hq hR
  let c := Real.sqrt (a ^ 3)
  have hc2 : c ^ 2 = a ^ 3 := Real.sq_sqrt (by positivity)
  let F (X : Config 1) := c * b (a • X)
  have hF : IsTest F :=
    ⟨contDiff_const.mul (hb.smooth.comp (contDiff_const_smul _)),
      (hb.compact.comp_smul ha.ne').mul_left⟩
  have hScale (f : Config 1 → ℝ) :
      (∫ X, f (a • X)) = (a ^ 3)⁻¹ * ∫ X, f X := by
    rw [Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le)]
    simp [finrank_euclideanSpace, Fintype.card_prod, smul_eq_mul]
  have hFnorm : (∫ X, F X ^ 2) = 1 := by
    simp only [F, mul_pow, integral_const_mul]
    rw [hScale (fun X => b X ^ 2), hbNorm, hc2, mul_one, mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  have hFkin (p : Fin 1 × Fin 3) :
      (∫ X, partialDeriv p F X ^ 2) = a ^ 2 * ∫ X, partialDeriv p b X ^ 2 := by
    have hbScale : ContDiff ℝ ∞ (fun X => b (a • X)) :=
      hb.smooth.comp (contDiff_const_smul a)
    have hderiv (X : Config 1) : partialDeriv p F X = c * (a * partialDeriv p b (a • X)) := by
      rw [show F = fun X => c * b (a • X) from rfl, partialDeriv_const_mul hbScale,
        partialDeriv_comp_smul, smul_eq_mul]
    simp_rw [hderiv, mul_pow, integral_const_mul]
    rw [hScale (fun X => partialDeriv p b X ^ 2), hc2]
    have ha3 : a ^ 3 ≠ 0 := pow_ne_zero _ ha.ne'
    field_simp
  let z : Config 1 := PiLp.single 2 (0, 0) ((1 + δ / 2) * R)
  have hz : ‖z‖ = (1 + δ / 2) * R := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let w (X : Config 1) := F (X - z)
  refine ⟨w, Division.isTest_translate hF z, ?_, ?_, ?_⟩
  · rw [show w = fun X => F (X - z) from rfl]
    exact (integral_sub_right_eq_self (fun X => F X ^ 2) z).trans hFnorm
  · have hkin (p : Fin 1 × Fin 3) :
        (∫ X, partialDeriv p w X ^ 2) = a ^ 2 * ∫ X, partialDeriv p b X ^ 2 := by
      rw [show w = fun X => F (X - z) from rfl, Division.partialDeriv_translate]
      exact (integral_sub_right_eq_self (fun X => partialDeriv p F X ^ 2) z).trans (hFkin p)
    simp_rw [hkin, ← Finset.mul_sum]
    change 1 / 2 * (a ^ 2 * ∑ p, ∫ X, partialDeriv p b X ^ 2) = q ^ 2 * K / R ^ 2
    rw [mul_left_comm, ← show K = 1 / 2 * _ from rfl]
    dsimp only [a]
    rw [div_pow, div_mul_eq_mul_div]
  · intro X hX
    have harg : ‖a • (X - z)‖ ≤ B :=
      hB _ (subset_tsupport _ (right_ne_zero_of_mul (show c * b (a • (X - z)) ≠ 0 from hX)))
    rw [norm_smul, Real.norm_of_nonneg ha.le] at harg
    have haR : a * (δ * R / 2) = max B 1 := by
      dsimp only [a, q]
      field_simp
    have hnear : ‖X - z‖ ≤ δ * R / 2 := by
      apply (mul_le_mul_iff_right₀ ha).mp
      rw [haR]
      exact harg.trans (le_max_left B 1)
    have hr := norm_sub_le X (X - z)
    rw [sub_sub_cancel, hz] at hr
    have hr' := norm_add_le (X - z) z
    rw [sub_add_cancel, hz] at hr'
    have hnorm : ‖pos X 0‖ = ‖X‖ := by
      have he : oneConfig (pos X 0) = X := by
        apply ext_pos
        intro i
        rw [pos_oneConfig, Subsingleton.elim i 0]
      rw [← oneConfig.norm_map, he]
    rw [hnorm]
    constructor <;> linarith


section SignedTensor

variable {n : ℕ} (j : Fin (n + 1))

private lemma measurableEmbedding_sectorJoin :
    MeasurableEmbedding (fun p : Config 1 × Config n => (oneLeaves j).join p.1 p.2) := by
  let e := oneLeaves j
  have hc : Continuous (fun p : Config 1 × Config n => e.join p.1 p.2) :=
    e.joinL.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
  exact hc.measurableEmbedding fun p q h =>
    Prod.ext (by simpa only [e.leaving_join] using congrArg e.leaving h)
      (by simpa only [e.staying_join] using congrArg e.staying h)

private lemma integral_leaving_mul_staying (f : Config 1 → ℝ) (g : Config n → ℝ) :
    (∫ x, f ((oneLeaves j).leaving x) * g ((oneLeaves j).staying x)) =
      (∫ X, f X) * (∫ y, g y) := by
  rw [← (oneLeaves j).measurePreserving_join.integral_comp (measurableEmbedding_sectorJoin j)]
  simp only [(oneLeaves j).leaving_join, (oneLeaves j).staying_join,
    Measure.volume_eq_prod]
  exact integral_prod_mul f g

/-- A signed pointwise bound for the interaction is preserved after
integrating the labeled tensor. -/
lemma energyForm_sectorExteriorTensor_le_signed {mol : Molecule} {w : Config 1 → ℝ} {u : Config n → ℂ}
    (hw : IsTest w) (hu : IsTest u) {c : ℝ}
    (hC : ∀ x, sectorExteriorTensor j w u x ≠ 0 →
      mol.coulombEnergy x ≤ mol.coulombEnergy ((oneLeaves j).staying x) + c) :
    energyForm mol (sectorExteriorTensor j w u)
        (fun p => partialDeriv p (sectorExteriorTensor j w u)) ≤
      (∫ X, w X ^ 2) * energyForm mol u (fun p => partialDeriv p u) +
        (1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + c * (∫ X, w X ^ 2)) *
          (∫ y, ‖u y‖ ^ 2) := by
  let e := oneLeaves j
  let v := sectorExteriorTensor j w u
  let g (y : Config n) := (mol.coulombEnergy y + c) * ‖u y‖ ^ 2
  have hw2 : Integrable fun X => w X ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.hasH1Gradient.integrable_sq
  have hg : Integrable g := ((hu.hasH1Gradient.integrable_coulomb mol).add
    (hu.hasH1Gradient.integrable_sq.const_mul c)).congr (ae_of_all _ fun y => by
      simp only [g, add_mul, Pi.add_apply])
  have hf : Integrable fun x => w (e.leaving x) ^ 2 * g (e.staying x) := by
    rw [← e.measurePreserving_join.integrable_comp_emb (measurableEmbedding_sectorJoin j)]
    simpa only [Function.comp_def, e.leaving_join, e.staying_join, Measure.volume_eq_prod] using
      hw2.mul_prod hg
  have hv := (isTest_sectorExteriorTensor j hw hu).hasH1Gradient
  have hle : (∫ x, mol.coulombEnergy x * ‖v x‖ ^ 2) ≤
      (∫ X, w X ^ 2) * ((∫ y, mol.coulombEnergy y * ‖u y‖ ^ 2) + c * ∫ y, ‖u y‖ ^ 2) := by
    calc
      (∫ x, mol.coulombEnergy x * ‖v x‖ ^ 2) ≤
          ∫ x, w (e.leaving x) ^ 2 * g (e.staying x) := by
        refine integral_mono (hv.integrable_coulomb mol) hf fun x => ?_
        have hfx : w (e.leaving x) ^ 2 * g (e.staying x) =
            (mol.coulombEnergy (e.staying x) + c) * ‖v x‖ ^ 2 := by
          simp only [g, v, sectorExteriorTensor, e, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        rw [hfx]
        by_cases hx : v x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_right
            (hC x hx) (sq_nonneg _)
      _ = _ := by
        rw [integral_leaving_mul_staying j (fun X => w X ^ 2) g]
        unfold g
        simp_rw [add_mul]
        rw [integral_add (hu.hasH1Gradient.integrable_coulomb mol)
          (hu.hasH1Gradient.integrable_sq.const_mul c), integral_const_mul]
  rw [hv.energyForm_eq, hu.hasH1Gradient.energyForm_eq, integral_kinetic_sectorExteriorTensor j
    hw.smooth hu.smooth]
  change _ ≤ _ + (1 / 2 * _ + c * _) * _
  linarith only [hle]


end SignedTensor

section SignedWave

variable {n : ℕ} (j : Fin (n + 1))

private lemma sectorExteriorTagSign_norm (j : Fin (n + 1)) : ‖sectorExteriorTagSign j‖ = 1 := by
  unfold sectorExteriorTagSign
  rcases Int.units_eq_one_or
    (Perm.sign ((oneLeaves (0 : Fin (n + 1))).symm.trans (oneLeaves j))) with h | h <;> simp [h]

private lemma norm_sq_sum_of_uniqueTerm {ι : Type*} [Fintype ι] {f : ι → ℂ}
    (h : ∀ i k, i ≠ k → f i ≠ 0 → f k = 0) :
    ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  classical
  by_cases hn : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hn
    have hz (k : ι) (hk : k ≠ i) : f k = 0 := h i k hk.symm hi
    rw [Fintype.sum_eq_single i hz, Fintype.sum_eq_single i]
    intro k hk
    simp [hz k hk]
  · have hz (i : ι) : f i = 0 := not_not.mp (fun hf => hn ⟨i, hf⟩)
    simp [hz]

private lemma norm_sq_sectorExteriorWave {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    {A B : Set R3} (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (σ : Spins (n + 1)) (x : Config (n + 1)) :
    ‖sectorExteriorWave w u σ x‖ ^ 2 = ∑ j, ‖sectorExteriorSpinTensor j w u σ x‖ ^ 2 := by
  unfold sectorExteriorWave
  rw [norm_sq_sum_of_uniqueTerm]
  · simp only [norm_mul, sectorExteriorTagSign_norm, one_mul]
  · intro j k hjk hj
    have hj' : sectorExteriorSpinTensor j w u σ x ≠ 0 := right_ne_zero_of_mul hj
    rw [sectorExteriorSpinTensor_unique_tag hAB hwB huA hjk σ x hj', mul_zero]

private def separatedTagSupport (A B : Set R3) (j : Fin (n + 1)) : Set (Config (n + 1)) :=
  {x | pos x j ∈ B} ∩ ⋂ i : Fin n, {x | pos ((oneLeaves j).staying x) i ∈ A}

private lemma isClosed_separatedTagSupport {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B)
    (j : Fin (n + 1)) : IsClosed (separatedTagSupport A B j) :=
  (hB.preimage (continuous_pos j)).inter
    (isClosed_iInter fun i => hA.preimage
      ((continuous_pos i).comp (oneLeaves j).stayingL.continuous))

private lemma mem_separatedTagSupport_of_tensor_ne_zero {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} {A B : Set R3}
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (j : Fin (n + 1)) (σ : Spins (n + 1)) (x : Config (n + 1))
    (hx : sectorExteriorSpinTensor j w u σ x ≠ 0) : x ∈ separatedTagSupport A B j := by
  have hs : (sectorExteriorSpins j σ).1 = 0 := by
    by_contra hs
    exact hx (by simp [sectorExteriorSpinTensor, hs])
  have hw' : w ((oneLeaves j).leaving x) ≠ 0 := by
    intro hz
    exact hx (by simp [sectorExteriorSpinTensor, sectorExteriorTensor, hs, hz])
  have hu' : u (sectorExteriorSpins j σ).2 ((oneLeaves j).staying x) ≠ 0 := by
    intro hz
    exact hx (by simp [sectorExteriorSpinTensor, sectorExteriorTensor, hs, hz])
  refine ⟨?_, Set.mem_iInter.mpr (huA _ _ hu')⟩
  have hh := hwB _ hw'
  rwa [(oneLeaves j).pos_leaving, oneLeaves_inl] at hh

private lemma disjoint_separatedTagSupport {A B : Set R3} (hAB : Disjoint A B)
    {j k : Fin (n + 1)} (hjk : j ≠ k) : Disjoint (separatedTagSupport A B j)
      (separatedTagSupport A B k) := by
  refine Set.disjoint_left.mpr fun x hxj hxk => ?_
  obtain ⟨i, hi⟩ := exists_oneLeaves_inr hjk
  have hA : pos ((oneLeaves k).staying x) i ∈ A := Set.mem_iInter.mp hxk.2 i
  rw [(oneLeaves k).pos_staying, hi] at hA
  exact Set.disjoint_left.mp hAB hA hxj.1

private lemma norm_sq_sectorExteriorWaveGrad {w : Config 1 → ℝ} {u : Spins n → Config n → ℂ}
    {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B)
    (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (σ : Spins (n + 1)) (p : Fin (n + 1) × Fin 3) (x : Config (n + 1)) :
    ‖sectorExteriorWaveGrad w u σ p x‖ ^ 2 =
      ∑ j, ‖partialDeriv p (sectorExteriorSpinTensor j w u σ) x‖ ^ 2 := by
  have hzero (j : Fin (n + 1)) : ∀ x ∉ separatedTagSupport A B j,
      partialDeriv p (sectorExteriorSpinTensor j w u σ) x = 0 :=
    partialDeriv_eq_zero_of_notMem (isClosed_separatedTagSupport hA hB j)
      (fun z hz => not_not.mp (fun hn => hz (mem_separatedTagSupport_of_tensor_ne_zero hwB huA j σ z hn))) p
  unfold sectorExteriorWaveGrad
  rw [norm_sq_sum_of_uniqueTerm]
  · simp only [norm_mul, sectorExteriorTagSign_norm, one_mul]
  · intro j k hjk hj
    have hj' : x ∈ separatedTagSupport A B j := by
      by_contra h
      exact hj (by rw [hzero j x h, mul_zero])
    have hk : x ∉ separatedTagSupport A B k :=
      fun h => Set.disjoint_left.mp (disjoint_separatedTagSupport hAB hjk) hj' h
    rw [hzero k x hk, mul_zero]


private lemma energyForm_sectorExteriorWave {mol : Molecule} {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} (hw : IsTest w) (hu : ∀ σ, IsTest (u σ))
    {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B) (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A)
    (σ : Spins (n + 1)) :
    energyForm mol (sectorExteriorWave w u σ) (sectorExteriorWaveGrad w u σ) =
      ∑ j, energyForm mol (sectorExteriorSpinTensor j w u σ)
        (fun p => partialDeriv p (sectorExteriorSpinTensor j w u σ)) := by
  unfold energyForm
  rw [← integral_finsetSum _ fun j _ => by
    have h := (isTest_sectorExteriorSpinTensor j hw hu σ).hasH1Gradient
    exact h.integrable_kinetic.add (h.integrable_coulomb mol)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp_rw [norm_sq_sectorExteriorWave hAB hwB huA, norm_sq_sectorExteriorWaveGrad hA hB hAB hwB huA]
  rw [Finset.sum_comm (f := fun p j => ‖partialDeriv p (sectorExteriorSpinTensor j w u σ) x‖ ^ 2)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma sum_energyForm_sectorExteriorSpinTensor_le_signed {mol : Molecule} {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} (hw : IsTest w) (hu : ∀ σ, IsTest (u σ)) {Δ : ℝ}
    {A B : Set R3} (hC : ∀ x, pos x j ∈ B →
      (∀ i, pos ((oneLeaves j).staying x) i ∈ A) →
      mol.coulombEnergy x ≤ mol.coulombEnergy ((oneLeaves j).staying x) + Δ)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B) (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A) :
    (∑ σ, energyForm mol (sectorExteriorSpinTensor j w u σ)
      (fun p => partialDeriv p (sectorExteriorSpinTensor j w u σ))) ≤
      (∫ X, w X ^ 2) * (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) +
        (1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + Δ * (∫ X, w X ^ 2)) *
          sectorNormSq u := by
  rw [← Equiv.sum_comp (sectorExteriorSpins j).symm]
  simp only [sectorExteriorSpinTensor, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 2)]
  · simp only [ite_true, sectorNormSq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => energyForm_sectorExteriorTensor_le_signed j hw (hu σ)
      fun x hx => ?_
    have hl : w ((oneLeaves j).leaving x) ≠ 0 := by
      intro hz
      exact hx (by simp [sectorExteriorTensor, hz])
    have hr : u σ ((oneLeaves j).staying x) ≠ 0 := by
      intro hz
      exact hx (by simp [sectorExteriorTensor, hz])
    have h := hwB _ hl
    rw [(oneLeaves j).pos_leaving, oneLeaves_inl] at h
    exact hC x h (huA _ _ hr)
  · intro i hi
    simp [hi, energyForm, partialDeriv]

/-- The exterior wedge retains any signed pointwise upper bound for the
Coulomb interaction across the interior and exterior supports. -/
theorem exists_normalizedState_addExterior_signed {mol : Molecule} {w : Config 1 → ℝ}
    {u : Spins n → Config n → ℂ} (hw : IsTest w) (hu : ∀ σ, IsTest (u σ))
    (hwNorm : (∫ X, w X ^ 2) = 1) (huNorm : sectorNormSq u = 1)
    (ha : IsAntisymmetric u) {Δ : ℝ}
    {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hC : ∀ (j : Fin (n + 1)) (x : Config (n + 1)), pos x j ∈ B →
      (∀ i, pos ((oneLeaves j).staying x) i ∈ A) →
      mol.coulombEnergy x ≤ mol.coulombEnergy ((oneLeaves j).staying x) + Δ)
    (hwB : ∀ X, w X ≠ 0 → pos X 0 ∈ B) (huA : ∀ σ y, u σ y ≠ 0 → ∀ i, pos y i ∈ A) :
    ∃ t : State mol (n + 1), t.IsNormalized ∧ t.energy ≤
      (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) +
        1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + Δ := by
  let s := State.of (mol := mol) (sectorExteriorWave w u) (sectorExteriorWaveGrad w u)
    (hasH1Gradient_sectorExteriorWave hw hu) (sectorExteriorWave_antisymmetric ha)
  have hs : s.normSq = (n + 1 : ℝ) := by
    change sectorNormSq (sectorExteriorWave w u) = _
    rw [sectorNormSq_sectorExteriorWave hw hu hAB hwB huA, hwNorm, huNorm, mul_one, mul_one]
  let M := (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) +
        1 / 2 * (∑ p, ∫ X, partialDeriv p w X ^ 2) + Δ
  have he : s.energy ≤ (n + 1 : ℝ) * M := by
    simp only [State.energy_eq, s, State.of, energyForm_sectorExteriorWave hw hu hA hB hAB hwB huA]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin (n + 1), M := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa only [M, hwNorm, huNorm, mul_one, one_mul, add_assoc] using
          (sum_energyForm_sectorExteriorSpinTensor_le_signed j hw hu (hC j) hwB huA (mol := mol))
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]
  let c := (Real.sqrt (n + 1 : ℝ))⁻¹
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hc : c ^ 2 * (n + 1 : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  refine ⟨s.comb s c 0, ?_, ?_⟩
  · change (s.comb s c 0).normSq = 1
    calc
      _ = c ^ 2 * s.normSq := by
        simp only [State.normSq, State.comb, State.of, zero_smul, add_zero, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, Finset.mul_sum]
      _ = 1 := by rw [hs, hc]
  · change (s.comb s c 0).energy ≤ M
    have h := s.excess_comb s 0 c 0
    simp only [State.excess, zero_mul, sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero] at h
    rw [h]
    calc
      _ ≤ c ^ 2 * ((n + 1 : ℝ) * M) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = M := by rw [← mul_assoc, hc, one_mul]

end SignedWave


/-- The normalized exterior wave gains `κ / R` in Coulomb energy and
costs only `C / R²` in kinetic energy. -/
theorem exists_normalizedState_addChargedShell {mol : Molecule} {n : ℕ}
    {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hκ : (n : ℝ) / (1 - δ) - mol.totalCharge / (1 + 2 * δ) = -κ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → (∀ i, ‖mol.position i‖ ≤ δ * R) →
      ∀ {u : Spins n → Config n → ℂ}, (∀ σ, IsTest (u σ)) → sectorNormSq u = 1 →
        IsAntisymmetric u → (∀ σ y, u σ y ≠ 0 → ∀ i, ‖pos y i‖ ≤ δ * R) →
        ∃ t : State mol (n + 1), t.IsNormalized ∧ t.energy ≤
          (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) + C / R ^ 2 - κ / R := by
  obtain ⟨C, hC0, hW⟩ := exists_normalized_shellOrbital hδ
  refine ⟨C, hC0, fun {R} hR ha {u} hu huNorm huAnti huCore => ?_⟩
  obtain ⟨w, hw, hwNorm, hwK, hwShell⟩ := hW R hR
  let A : Set R3 := {y | ‖y‖ ≤ δ * R}
  let B : Set R3 := {y | R ≤ ‖y‖} ∩ {y | ‖y‖ ≤ (1 + δ) * R}
  have hA : IsClosed A := isClosed_le continuous_norm continuous_const
  have hB : IsClosed B :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun y hy hy' => by
    have hsep := mul_lt_mul_of_pos_right hδ1 hR
    exact (not_le_of_gt (by simpa only [one_mul] using hsep)) (hy'.1.trans hy)
  have hC j (x : Config (n + 1)) (hx : pos x j ∈ B)
      (hy : ∀ i, pos ((oneLeaves j).staying x) i ∈ A) :
      mol.coulombEnergy x ≤ mol.coulombEnergy ((oneLeaves j).staying x) + (-κ / R) := by
    have h := coulombEnergy_sub_staying_le_chargedShell j x hδ1 hR hκ ha hy hx.1 hx.2
    linarith
  obtain ⟨t, ht, htE⟩ :=
    exists_normalizedState_addExterior_signed hw hu hwNorm huNorm huAnti hA hB hAB hC hwShell huCore
  refine ⟨t, ht, ?_⟩
  rw [hwK] at htE
  simpa only [neg_div, sub_eq_add_neg] using htE


/-- A core that approaches the integer energy at order `R⁻²` suffices
for the strict drop, since the exterior charge gains order `R⁻¹`. -/
theorem groundEnergy_succ_lt_of_localizedCore {mol : Molecule} {n : ℕ} {E : ℝ}
    (hE : (E : EReal) = groundEnergy mol n) (hZ : (n : ℝ) < mol.totalCharge)
    (hCore : ∀ δ > 0, ∃ C ≥ (0 : ℝ), ∃ R₀ : ℝ, ∀ R ≥ R₀,
      ∃ u : Spins n → Config n → ℂ, (∀ σ, IsTest (u σ)) ∧ sectorNormSq u = 1 ∧
        IsAntisymmetric u ∧ (∀ σ y, u σ y ≠ 0 → ∀ i, ‖pos y i‖ ≤ δ * R) ∧
        (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) ≤ E + C / R ^ 2) :
    groundEnergy mol (n + 1) < groundEnergy mol n := by
  obtain ⟨δ, κ, hδ, hδ1, hκ, hCoef⟩ := exists_charged_shell_coefficients
    (Nat.cast_nonneg (α := ℝ) n) hZ
  obtain ⟨C, hC, R₀, hCore⟩ := hCore δ hδ
  obtain ⟨S, hS, hShell⟩ := exists_normalizedState_addChargedShell (mol := mol) hδ hδ1 hCoef
  let A := ∑ i, ‖mol.position i‖
  let R := max (max R₀ (A / δ)) ((C + S) / κ) + 1
  have hR₀ : R₀ ≤ R := by
    dsimp only [R]
    linarith [(le_max_left R₀ (A / δ)).trans (le_max_left _ ((C + S) / κ))]
  have hR : 0 < R := by
    dsimp only [R]
    have h : 0 ≤ (C + S) / κ := by positivity
    linarith [h.trans (le_max_right (max R₀ (A / δ)) _)]
  have hN (i : Fin mol.numNuclei) : ‖mol.position i‖ ≤ δ * R := by
    have hA : A / δ ≤ R := by
      dsimp only [R]
      linarith [(le_max_right R₀ (A / δ)).trans (le_max_left _ ((C + S) / κ))]
    have hAi : ‖mol.position i‖ ≤ A := Finset.single_le_sum
      (f := fun i => ‖mol.position i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [div_le_iff₀ hδ, mul_comm] at hA
    exact hAi.trans hA
  obtain ⟨u, hu, huNorm, huAnti, huCore, huE⟩ := hCore R hR₀
  obtain ⟨t, ht, htE⟩ := hShell hR hN hu huNorm huAnti huCore
  have hgain : (C + S) / R ^ 2 < κ / R := by
    have hx : (C + S) / κ < R := by
      dsimp only [R]
      linarith [le_max_right (max R₀ (A / δ)) ((C + S) / κ)]
    rw [div_lt_iff₀ hκ, mul_comm] at hx
    rw [div_lt_div_iff₀ (pow_pos hR _) hR]
    have hh := mul_lt_mul_of_pos_right hx hR
    nlinarith
  have htlt : t.energy < E := by
    rw [add_div] at hgain
    linarith
  rw [← hE]
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr htlt)
  exact iInf_le (fun s : {s : State mol (n + 1) // s.IsNormalized} => (s.1.energy : EReal)) ⟨t, ht⟩

end MolecularGround.Fractional
