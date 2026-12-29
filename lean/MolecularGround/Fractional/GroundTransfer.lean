module

public import MolecularGround.Fractional.Factors
public import MolecularGround.Fractional.InverseStatements
public import MolecularGround.Analysis.RealFormSpace

/-!
# Ground transfer after the common-density cutoff bound

The complex competitor retains its original kinetic trace. Its real part is
used only to test least kinetic energy.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private lemma hasSum_parts {f : ℕ ⊕ ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j) {S : ℝ}
    (h : HasSum (fun i => f (.inl i) + f (.inr i)) S) : HasSum f S := by
  have h1 : Summable (f ∘ .inl) := h.summable.of_nonneg_of_le (fun i => h0 _) fun i =>
    le_add_of_nonneg_right (h0 _)
  have h2 : Summable (f ∘ .inr) := h.summable.of_nonneg_of_le (fun i => h0 _) fun i =>
    le_add_of_nonneg_left (h0 _)
  rw [h.unique (h1.hasSum.add h2.hasSum)]
  exact h1.hasSum.sum h2.hasSum

namespace DensityMatrix

variable {N : ℝ}

lemma integral_norm_sq_orbital {𝕜 : Type} [RCLike 𝕜] (γ : DensityMatrix 𝕜 N) {i : ℕ}
    (hi : γ.occupation i ≠ 0) : ∫ x, ‖γ.orbital i x‖ ^ 2 = 1 := by
  have h := γ.orthonormal i i hi hi
  simp only [inner_self_eq_norm_sq_to_K, ite_true, ← RCLike.ofReal_pow] at h
  rw [integral_ofReal] at h
  exact_mod_cast h

variable (γ : DensityMatrix ℝ N)

/-- A density matrix with real orbitals as one with complex orbitals. -/
def toComplex : DensityMatrix ℂ N where
  orbital i x := (γ.orbital i x : ℂ)
  occupation := γ.occupation
  memLp i hi := Complex.ofRealCLM.comp_memLp' (γ.memLp i hi)
  orthonormal i j hi hj := by
    have h1 : ∀ x, inner ℂ (γ.orbital i x : ℂ) (γ.orbital j x : ℂ) =
        ((⟪γ.orbital i x, γ.orbital j x⟫_ℝ : ℝ) : ℂ) := fun x => by
      simp only [RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
    simp only [h1]
    rw [integral_complex_ofReal, γ.orthonormal i j hi hj]
    split_ifs <;> simp
  occupation_nonneg := γ.occupation_nonneg
  occupation_le_two := γ.occupation_le_two
  trace := γ.trace

variable {γ}

lemma HasEnergy.toComplex {v : R3 → ℝ} {E : ℝ} (h : γ.HasEnergy v E) :
    γ.toComplex.HasEnergy v E := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, fun i hi => (he i hi).ofReal (γ.memLp i hi), hs⟩

/-- **Bessel's inequality** for the orbitals of a density matrix. -/
lemma sum_norm_integral_inner_sq_le {𝕜 : Type} [RCLike 𝕜] (γ : DensityMatrix 𝕜 N) {f : R3 → 𝕜}
    (hf : MemLp f 2 volume) (s : Finset ℕ) :
    ∑ i ∈ s, γ.occupation i * ‖∫ x, inner 𝕜 (γ.orbital i x) (f x)‖ ^ 2 ≤
      2 * ∫ x, ‖f x‖ ^ 2 := by
  classical
  let w : {i // γ.occupation i ≠ 0} → Lp 𝕜 2 (volume : Measure R3) := fun i =>
    (γ.memLp i i.2).toLp _
  have h1 : ∀ i, inner 𝕜 (w i) (hf.toLp f) = ∫ x, inner 𝕜 (γ.orbital i x) (f x) := fun i =>
    inner_eq_integral_of_ae (γ.memLp i i.2).coeFn_toLp hf.coeFn_toLp
  have h2 : Orthonormal 𝕜 w := orthonormal_iff_ite.2 fun i j => by
    rw [inner_eq_integral_of_ae (γ.memLp i i.2).coeFn_toLp (γ.memLp j j.2).coeFn_toLp,
      γ.orthonormal i j i.2 j.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  have h3 := h2.sum_inner_products_le (hf.toLp f) (s := s.subtype fun i => γ.occupation i ≠ 0)
  rw [show ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 by
    rw [Lp.norm_toLp]
    exact toReal_eLpNorm_sq hf] at h3
  rw [← Finset.sum_filter_of_ne (p := fun i => γ.occupation i ≠ 0) fun i _ h h0 => h (by simp [h0]),
    ← Finset.sum_subtype_eq_sum_filter]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left h3 zero_le_two))
  rw [h1]
  exact mul_le_mul_of_nonneg_right (γ.occupation_le_two i) (sq_nonneg _)

variable (γ : DensityMatrix ℂ N)

/-- The maps `z ↦ √nᵢ Re z` and `z ↦ √nᵢ Im z`. -/
def partCLM : ℕ ⊕ ℕ → ℂ →L[ℝ] ℝ :=
  Sum.elim (fun i => √(γ.occupation i) • Complex.reCLM) fun i => √(γ.occupation i) • Complex.imCLM

/-- The functions `√nᵢ Re φᵢ` and `√nᵢ Im φᵢ`. -/
def part (j : ℕ ⊕ ℕ) (x : R3) : ℝ := γ.partCLM j (γ.orbital (j.elim id id) x)

lemma partCLM_sq_add (i : ℕ) (z : ℂ) :
    γ.partCLM (.inl i) z ^ 2 + γ.partCLM (.inr i) z ^ 2 = γ.occupation i * ‖z‖ ^ 2 := by
  have h := Real.sq_sqrt (γ.occupation_nonneg i)
  simp only [partCLM, Sum.elim_inl, Sum.elim_inr, smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_pow, h, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma partCLM_eq_zero {j : ℕ ⊕ ℕ} (hj : γ.occupation (j.elim id id) = 0) : γ.partCLM j = 0 := by
  rcases j with i | i <;> simp_all [partCLM]

lemma part_eq_zero {j : ℕ ⊕ ℕ} (hj : γ.occupation (j.elim id id) = 0) : γ.part j = fun _ => 0 :=
  funext fun x => by simp only [part, γ.partCLM_eq_zero hj, zero_apply]

lemma memLp_part (j : ℕ ⊕ ℕ) : MemLp (γ.part j) 2 volume := by
  by_cases hj : γ.occupation (j.elim id id) = 0
  · exact γ.part_eq_zero hj ▸ MemLp.zero
  · exact (γ.partCLM j).comp_memLp' (γ.memLp _ hj)

lemma hasDensity_part {ρ : R3 → ℝ} (h : γ.HasDensity ρ) :
    ∀ᵐ x, HasSum (fun j => γ.part j x ^ 2) (ρ x) := by
  filter_upwards [h] with x hx
  exact hasSum_parts (fun j => sq_nonneg _) (hx.congr_fun fun i => γ.partCLM_sq_add i _)

lemma hasSum_integral_part_sq : HasSum (fun j => ∫ x, γ.part j x ^ 2) (N : ℝ) := by
  refine hasSum_parts (fun j => integral_nonneg fun x => sq_nonneg _)
    (γ.trace.congr_fun fun i => ?_)
  rw [← integral_add (γ.memLp_part _).integrable_sq (γ.memLp_part _).integrable_sq]
  simp only [part, Sum.elim_inl, Sum.elim_inr, id, partCLM_sq_add, integral_const_mul]
  by_cases hi : γ.occupation i = 0
  · simp [hi]
  · rw [integral_norm_sq_orbital γ hi, mul_one]

/-- The real part of `γ` is at most `2`. -/
lemma tsum_integral_part_mul_sq_le {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    ∑' j, (∫ x, γ.part j x * f x) ^ 2 ≤ 2 * ∫ x, f x ^ 2 := by
  have hfC : MemLp (fun x => (f x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hf
  have h1 : ∀ i, (∫ x, γ.part (.inl i) x * f x) ^ 2 + (∫ x, γ.part (.inr i) x * f x) ^ 2 =
      γ.occupation i * ‖∫ x, inner ℂ (γ.orbital i x) (f x : ℂ)‖ ^ 2 := fun i => by
    by_cases hi : γ.occupation i = 0
    · simp [hi, γ.part_eq_zero (j := .inl i) hi, γ.part_eq_zero (j := .inr i) hi]
    have h2 : Integrable fun x => γ.orbital i x * (f x : ℂ) := (γ.memLp i hi).integrable_mul hfC
    have h3 : ∀ j : ℕ ⊕ ℕ, j.elim id id = i →
        ∫ x, γ.part j x * f x = γ.partCLM j (∫ x, γ.orbital i x * (f x : ℂ)) := fun j hj => by
      rw [← ContinuousLinearMap.integral_comp_comm _ h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [part, hj]
      rw [mul_comm (γ.orbital i x), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    rw [h3 _ rfl, h3 _ rfl, partCLM_sq_add, ← RCLike.norm_conj, ← integral_conj]
    simp [RCLike.inner_apply, mul_comm]
  have h2 : Summable fun i => (∫ x, γ.part (.inl i) x * f x) ^ 2 +
      (∫ x, γ.part (.inr i) x * f x) ^ 2 := by
    simp only [h1]
    exact summable_of_sum_le (fun i => mul_nonneg (γ.occupation_nonneg i) (sq_nonneg _))
      (γ.sum_norm_integral_inner_sq_le hfC)
  rw [(hasSum_parts (f := fun j => (∫ x, γ.part j x * f x) ^ 2) (fun j => sq_nonneg _)
    h2.hasSum).tsum_eq]
  refine h2.tsum_le_of_sum_le fun s => ?_
  simpa only [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    γ.sum_norm_integral_inner_sq_le hfC s

/-- Realification preserves the density and the finite kinetic trace. -/
theorem exists_real_kinetic {ρ : R3 → ℝ} {T : ℝ}
    (hρ : γ.HasDensity ρ) (hT : γ.HasKineticEnergy T) :
    ∃ η : DensityMatrix ℝ N, η.HasDensity ρ ∧ η.HasKineticEnergy T := by
  obtain ⟨g, hg, hT⟩ := hT
  obtain ⟨V, _, _, _, J, hJ, hJV, hin, hkin⟩ := exists_kineticSpace
  have hpart : ∀ j, HasH1Gradient (γ.part j) fun c x => γ.partCLM j (g (j.elim id id) c x) :=
    fun j => by
      by_cases hj : γ.occupation (j.elim id id) = 0
      · have h := HasH1Gradient.sum (f := fun (_ : Fin 0) (_ : R3) => (0 : ℝ))
          (g := fun _ _ _ => 0) ∅ (by simp)
        simpa only [γ.part_eq_zero hj, γ.partCLM_eq_zero hj, Finset.sum_empty, zero_apply] using h
      · exact (hg _ hj).clm _
  choose p hp using fun j => hJV _ _ (hpart j)
  have hnorm : ∀ j, ‖p j‖ ^ 2 = (∫ x, γ.part j x ^ 2) +
      ∫ x, ∑ c, γ.partCLM j (g (j.elim id id) c x) ^ 2 := fun j => by
    rw [← real_inner_self_eq_norm_sq, hin (hpart j) (hpart j) (hp j) (hp j)]
    simp only [← sq]
  have hi : ∀ j, Integrable fun x => ∑ c, γ.partCLM j (g (j.elim id id) c x) ^ 2 := fun j =>
    integrable_finsetSum _ fun c _ => ((hpart j).memLp_gradient c).integrable_sq
  have hs : HasSum (fun j => ∫ x, ∑ c, γ.partCLM j (g (j.elim id id) c x) ^ 2) (2 * T) := by
    refine hasSum_parts (fun j => integral_nonneg fun x => Finset.sum_nonneg fun c _ =>
      sq_nonneg _) ((hT.mul_left 2).congr_fun fun i => ?_)
    rw [← integral_add (hi _) (hi _)]
    simp only [← Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr, id, partCLM_sq_add,
      ← Finset.mul_sum, integral_const_mul]
    ring
  have hpsum : HasSum (fun j => ‖p j‖ ^ 2) (N + 2 * T) := by
    simpa only [hnorm] using γ.hasSum_integral_part_sq.add hs
  have himp : ∀ j (f : Lp ℝ 2 (volume : Measure R3)),
      ⟪J (p j), f⟫_ℝ = ∫ x, γ.part j x * f x := fun j f => by
    rw [inner_eq_integral_of_ae (hp j) .rfl]
    simp only [Real.inner_apply]
  have hno : ∀ f : Lp ℝ 2 (volume : Measure R3), ‖f‖ ^ 2 = ∫ x, f x ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae .rfl .rfl]
    simp only [Real.inner_apply, ← sq]
  have hN : ∑' j, ‖J (p j)‖ ^ 2 = N := by
    rw [← γ.hasSum_integral_part_sq.tsum_eq]
    refine tsum_congr fun j => (hno _).trans (integral_congr_ae ?_)
    filter_upwards [hp j] with x hx
    rw [hx]
  obtain ⟨η, e, he, hsum, hd⟩ := exists_densityMatrix_of_vectors J hJ hpsum.summable
    (m := 0) (α := Fin.elim0) (β := Fin.elim0) (by simpa using hN) fun f => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, himp, hno f]
      exact ⟨tsum_nonneg fun _ => sq_nonneg _, γ.tsum_integral_part_mul_sq_le (Lp.memLp f)⟩
  refine ⟨η, ?_, (hkin η e T he).2 ?_⟩
  · simpa using hd ρ (by
      filter_upwards [γ.hasDensity_part hρ, ae_all_iff.2 hp] with x hρx hpx
      simpa only [hpx] using hρx)
  · have h := hasSum_norm_sq_map hpsum.summable hsum (.id ℝ V)
    simpa [norm_smul, mul_pow, Real.sq_sqrt (η.occupation_nonneg _), hpsum.tsum_eq] using h

theorem hasKineticEnergy_unique {𝕜 : Type} [RCLike 𝕜] {X : DensityMatrix 𝕜 N} {T U : ℝ}
    (hT : X.HasKineticEnergy T) (hU : X.HasKineticEnergy U) : T = U := by
  obtain ⟨g, hg, hT⟩ := hT
  obtain ⟨k, hk, hU⟩ := hU
  refine (hT.congr_fun fun i => ?_).unique hU
  by_cases hi : X.occupation i = 0
  · simp [hi]
  · congr 2
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 ((hg i hi).gradient_ae_eq (hk i hi) .rfl)] with x hx
    simp only [hx]

private theorem real_formValue_unique {f w : R3 → ℝ} {E F : ℝ} (hw : InClosableClass ℝ w)
    (hm : MemLp f 2 volume) (hE : HasClosedFormValue w f E)
    (hF : HasClosedFormValue w f F) : E = F := by
  let d := formDataOfInC2 w hw
  obtain ⟨y, hy, hyE⟩ := d.domain_of_closureValue hm hE
  obtain ⟨z, hz, hzF⟩ := d.domain_of_closureValue hm hF
  rw [d.formEmbed_injective (hy.trans hz.symm), hzF] at hyE
  exact hyE.symm

theorem hasEnergy_unique {X : DensityMatrix ℝ N} {w : R3 → ℝ} {E F : ℝ}
    (hw : InClosableClass ℝ w) (hE : X.HasEnergy w E) (hF : X.HasEnergy w F) : E = F := by
  obtain ⟨e, he, hE⟩ := hE
  obtain ⟨f, hf, hF⟩ := hF
  refine (hE.congr_fun fun i => ?_).unique hF
  by_cases hi : X.occupation i = 0
  · simp [hi]
  · rw [real_formValue_unique hw (X.memLp i hi) (he i hi) (hf i hi)]

private theorem hasEnergy_complex_unique {X : DensityMatrix ℂ N} {w : R3 → ℝ} {E F : ℝ}
    (hw : InClosableClass ℝ w) (hE : X.HasEnergy w E) (hF : X.HasEnergy w F) : E = F := by
  obtain ⟨e, he, hE⟩ := hE
  obtain ⟨f, hf, hF⟩ := hF
  refine (hE.congr_fun fun i => ?_).unique hF
  by_cases hi : X.occupation i = 0
  · simp [hi]
  · have hm := X.memLp i hi
    obtain ⟨er, ei, her, hei, heq⟩ := (he i hi).re_im hw hm
    obtain ⟨fr, fi, hfr, hfi, hfq⟩ := (hf i hi).re_im hw hm
    rw [← heq, ← hfq, real_formValue_unique hw (Complex.reCLM.comp_memLp' hm) her hfr,
      real_formValue_unique hw (Complex.imCLM.comp_memLp' hm) hei hfi]

end DensityMatrix

/-- A unique finite witness evaluates the extended trace. -/
theorem extendedTrace_eq_of_unique {P : ℝ → Prop} {E : ℝ} (hE : P E)
    (huniq : ∀ F, P F → F = E) : extendedTrace P = (E : EReal) := by
  unfold extendedTrace
  apply le_antisymm
  · exact iInf_le (fun F : {F : ℝ // P F} => (F.1 : EReal)) ⟨E, hE⟩
  · exact le_iInf fun F => by rw [huniq F.1 F.2]

/-- The cutoff bound transfers ground minimality once both finite traces are known. -/
theorem groundTransfer : GroundTransfer := by
  intro N T U F E ρ w X Y _ hw hX hY hground hE hU hF hbound
  have hUtrace := extendedTrace_eq_of_unique hU
    (fun _ h => DensityMatrix.hasKineticEnergy_unique h hU)
  have hFtrace := extendedTrace_eq_of_unique hF
    (fun _ h => DensityMatrix.hasEnergy_unique ((inClosableClass_complex_iff_real w).mp hw) h hF)
  have hsum : U + F ≤ T + E := by
    rwa [hUtrace, hFtrace, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hbound
  obtain ⟨Z, hZρ, hZU⟩ := Y.exists_real_kinetic hY hU
  have hTU := hX.2.2 Z U hZρ hZU
  have hFE : F ≤ E := by linarith
  obtain ⟨G, hG, hmin⟩ := hground
  have hEG := DensityMatrix.hasEnergy_complex_unique
    ((inClosableClass_complex_iff_real w).mp hw) hE hG
  exact ⟨F, hF, fun A B hB => hFE.trans (hEG ▸ hmin A.toComplex B hB.toComplex)⟩

end MolecularGround.Fractional
