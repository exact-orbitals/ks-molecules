module

public import MolecularGround.Analysis.KineticChange
public import MolecularGround.Analysis.RealFormSpace

/-!
# The real part of a complex density matrix

Let `γ = ∑ᵢ nᵢ |φᵢ⟩⟨φᵢ|` be a density matrix with complex orbitals. Its real part is
`∑ⱼ |pⱼ⟩⟨pⱼ|`, where the functions `pⱼ` are `√nᵢ Re φᵢ` and `√nᵢ Im φᵢ`. By Bessel's inequality it
lies between `0` and `2`, and it has the trace `N` and the density of `γ`. For a real potential the
functions `pⱼ` are in the domain of the closed form, and the sum of its values at `pⱼ` is the energy
of `γ`. So the theorem about density matrices from vectors in a form domain gives a density matrix
with real orbitals, the same density and the same energy. If the kinetic energy of `γ` is finite,
then the same theorem in the intersection of the form domain with `H¹(ℝ³)` also gives finite kinetic
energy (`DensityMatrix.exists_real`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- **The intersection of two spaces** `V` and `W` that are embedded in `L`, as a Hilbert space `U`
with the maps `A` and `B` to `V` and `W`. -/
lemma exists_intersection {V W L : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] {J : V →L[ℝ] L} {K : W →L[ℝ] L}
    (hJ : Function.Injective J) (hK : Function.Injective K) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (_ : CompleteSpace U)
      (A : U →L[ℝ] V) (B : U →L[ℝ] W), (∀ z, J (A z) = K (B z)) ∧ Function.Injective (J ∘L A) ∧
      ∀ x y, J x = K y → ∃ z, A z = x ∧ B z = y ∧ ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  let D : WithLp 2 (V × W) →L[ℝ] L := J ∘L WithLp.fstL 2 ℝ V W - K ∘L WithLp.sndL 2 ℝ V W
  have hD : ∀ z : D.ker, J z.1.fst = K z.1.snd := fun z => sub_eq_zero.1 z.2
  refine ⟨D.ker, inferInstance, inferInstance, inferInstance, WithLp.fstL 2 ℝ V W ∘L D.ker.subtypeL,
    WithLp.sndL 2 ℝ V W ∘L D.ker.subtypeL, hD, fun z z' h => ?_, fun x y h => ?_⟩
  · have h1 : z.1.fst = z'.1.fst := hJ h
    have h2 : z.1.snd = z'.1.snd := hK (by rw [← hD, ← hD, h1])
    exact Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext h1 h2))
  · exact ⟨⟨WithLp.toLp 2 (x, y), sub_eq_zero.2 h⟩, rfl, rfl, WithLp.prod_norm_sq_eq_of_L2 _⟩

lemma hasSum_of_add {f : ℕ ⊕ ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j) {S : ℝ}
    (h : HasSum (fun i => f (.inl i) + f (.inr i)) S) : HasSum f S := by
  have h1 : Summable (f ∘ .inl) := h.summable.of_nonneg_of_le (fun i => h0 _) fun i =>
    le_add_of_nonneg_right (h0 _)
  have h2 : Summable (f ∘ .inr) := h.summable.of_nonneg_of_le (fun i => h0 _) fun i =>
    le_add_of_nonneg_left (h0 _)
  rw [h.unique (h1.hasSum.add h2.hasSum)]
  exact h1.hasSum.sum h2.hasSum

namespace DensityMatrix

variable {N : ℕ}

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
  exact hasSum_of_add (fun j => sq_nonneg _) (hx.congr_fun fun i => γ.partCLM_sq_add i _)

lemma hasSum_integral_part_sq : HasSum (fun j => ∫ x, γ.part j x ^ 2) (N : ℝ) := by
  refine hasSum_of_add (fun j => integral_nonneg fun x => sq_nonneg _)
    (γ.trace.congr_fun fun i => ?_)
  rw [← integral_add (γ.memLp_part _).integrable_sq (γ.memLp_part _).integrable_sq]
  simp only [part, Sum.elim_inl, Sum.elim_inr, id, partCLM_sq_add, integral_const_mul]
  by_cases hi : γ.occupation i = 0
  · simp [hi]
  · rw [γ.integral_norm_sq_orbital hi, mul_one]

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
  rw [(hasSum_of_add (f := fun j => (∫ x, γ.part j x * f x) ^ 2) (fun j => sq_nonneg _)
    h2.hasSum).tsum_eq]
  refine h2.tsum_le_of_sum_le fun s => ?_
  simpa only [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    γ.sum_norm_integral_inner_sq_le hfC s

/-- The vectors of the form domain that belong to the real and imaginary parts. -/
lemma exists_part_domain {v : R3 → ℝ} (hv : InClosableClass ℝ v) {i : ℕ} {E : ℝ}
    (hE : γ.occupation i ≠ 0 → HasClosedFormValue v (γ.orbital i) E) :
    ∃ y z : UniformSpace.Completion (formDataOfInC2 v hv).Test,
      (formDataOfInC2 v hv).formEmbed y = (γ.memLp_part (.inl i)).toLp _ ∧
      (formDataOfInC2 v hv).formEmbed z = (γ.memLp_part (.inr i)).toLp _ ∧
      ‖y‖ ^ 2 + ‖z‖ ^ 2 = γ.occupation i * E + (formDataOfInC2 v hv).shift * γ.occupation i := by
  set d := formDataOfInC2 v hv
  by_cases hi : γ.occupation i = 0
  · have h0 : ∀ j : ℕ ⊕ ℕ, j.elim id id = i → 0 = (γ.memLp_part j).toLp _ := fun j hj =>
      ((MemLp.toLp_eq_toLp_iff _ (MemLp.zero (ε := ℝ))).2 (ae_of_all _ fun x => by
        simp [γ.part_eq_zero (j := j) (hj ▸ hi)])).symm
    exact ⟨0, 0, (map_zero _).trans (h0 (.inl i) rfl), (map_zero _).trans (h0 (.inr i) rfl),
      by simp [hi]⟩
  · have hφ := γ.memLp i hi
    obtain ⟨a, b, ha, hb, hab⟩ := (hE hi).re_im hv hφ
    have hr : MemLp (fun x => (γ.orbital i x).re) 2 volume := Complex.reCLM.comp_memLp' hφ
    have hi' : MemLp (fun x => (γ.orbital i x).im) 2 volume := Complex.imCLM.comp_memLp' hφ
    obtain ⟨y, hy, -⟩ := d.domain_of_closureValue hr ha
    obtain ⟨z, hz, -⟩ := d.domain_of_closureValue hi' hb
    have hm : (∫ x, (γ.orbital i x).re ^ 2) + ∫ x, (γ.orbital i x).im ^ 2 = 1 := by
      rw [← integral_add hr.integrable_sq hi'.integrable_sq, ← γ.integral_norm_sq_orbital hi]
      exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_im _).symm)
    refine ⟨√(γ.occupation i) • y, √(γ.occupation i) • z, ?_, ?_, ?_⟩
    · rw [map_smul, hy]
      rfl
    · rw [map_smul, hz]
      rfl
    · simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (γ.occupation_nonneg i)]
      linear_combination γ.occupation i * (d.norm_sq_of_closureValue hr ha hy +
        d.norm_sq_of_closureValue hi' hb hz + hab + d.shift * hm)

/-- **The real part.** Let the functions `√nᵢ Re φᵢ` and `√nᵢ Im φᵢ` be in the range of an injective
map `K : W → L²`, with summable squares of the norms in `W`. Then the real part of `γ` is a density
matrix with the density and the energy of `γ`, and its orbitals have the same property. -/
theorem exists_real_of_embedding {v : R3 → ℝ} (hv : InClosableClass ℝ v) {E : ℝ}
    (hE : γ.HasEnergy v E) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (K : W →L[ℝ] Lp ℝ 2 (volume : Measure R3)) (hK : Function.Injective K)
    {q : ℕ ⊕ ℕ → W} (hq : Summable fun j => ‖q j‖ ^ 2) (hKq : ∀ j, K (q j) =ᵐ[volume] γ.part j) :
    ∃ (γ' : DensityMatrix ℝ N) (b : ℕ → W), γ'.HasEnergy v E ∧
      (∀ ρ, γ.HasDensity ρ → γ'.HasDensity ρ) ∧
      (∀ i, γ'.occupation i ≠ 0 → K (b i) =ᵐ[volume] γ'.orbital i) ∧
      Summable fun i => γ'.occupation i * ‖b i‖ ^ 2 := by
  obtain ⟨e, he, hs⟩ := hE
  let d := formDataOfInC2 v hv
  choose y z hy hz hyz using fun i => γ.exists_part_domain hv (he i)
  -- the vectors `√nᵢ Re φᵢ` and `√nᵢ Im φᵢ` in the form domain and in `W`
  let w : ℕ ⊕ ℕ → UniformSpace.Completion d.Test := Sum.elim y z
  have hw : HasSum (fun j => ‖w j‖ ^ 2) (E + d.shift * N) :=
    hasSum_of_add (fun j => sq_nonneg _) ((hs.add (γ.trace.mul_left d.shift)).congr_fun hyz)
  have hwq : ∀ j, d.formEmbed (w j) = K (q j) := fun j => by
    refine .trans ?_ (Lp.ext ((hKq j).trans (γ.memLp_part j).coeFn_toLp.symm)).symm
    rcases j with i | i
    exacts [hy i, hz i]
  obtain ⟨U, _, _, _, A, B, hAB, hinj, hex⟩ := exists_intersection d.formEmbed_injective hK
  choose p hA hB hp using fun j => hex _ _ (hwq j)
  have hps : Summable fun j => ‖p j‖ ^ 2 := by simpa only [hp] using hw.summable.add hq
  have hJp : ∀ j, (d.formEmbed ∘L A) (p j) =ᵐ[volume] γ.part j := fun j => by
    rw [ContinuousLinearMap.comp_apply, hAB, hB]
    exact hKq j
  have hin : ∀ j (f : Lp ℝ 2 (volume : Measure R3)),
      ⟪(d.formEmbed ∘L A) (p j), f⟫_ℝ = ∫ x, γ.part j x * f x := fun j f => by
    rw [inner_eq_integral_of_ae (hJp j) .rfl]
    simp only [Real.inner_apply]
  have hno : ∀ f : Lp ℝ 2 (volume : Measure R3), ‖f‖ ^ 2 = ∫ x, f x ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae .rfl .rfl]
    simp only [Real.inner_apply, ← sq]
  have hN : ∑' j, ‖(d.formEmbed ∘L A) (p j)‖ ^ 2 = N := by
    rw [← γ.hasSum_integral_part_sq.tsum_eq]
    refine tsum_congr fun j => (hno _).trans (integral_congr_ae ?_)
    filter_upwards [hJp j] with x hx
    rw [hx]
  obtain ⟨γ', a, h1, h2, h3⟩ := exists_densityMatrix_of_vectors (N := N) (d.formEmbed ∘L A) hinj hps
    (m := 0) (α := Fin.elim0) (β := Fin.elim0) (by simpa using hN) fun f => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, hin, hno f]
      exact ⟨tsum_nonneg fun j => sq_nonneg _, γ.tsum_integral_part_mul_sq_le (Lp.memLp f)⟩
  have h4 : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (M : U →L[ℝ] X), HasSum (fun i => γ'.occupation i * ‖M (a i)‖ ^ 2) (∑' j, ‖M (p j)‖ ^ 2) := by
    intro X _ _ _ M
    simpa [norm_smul, mul_pow, Real.sq_sqrt (γ'.occupation_nonneg _)] using
      hasSum_norm_sq_map hps h2 M
  refine ⟨γ', fun i => B (a i), ⟨fun i => ‖A (a i)‖ ^ 2 - d.shift, fun i hi => ?_, ?_⟩,
    fun ρ hρ => ?_, fun i hi => ?_, (h4 B).summable⟩
  · exact γ'.hasClosedFormValue_orbital d hi (h1 i hi)
  · have h5 := (h4 A).sub (γ'.trace.mul_left d.shift)
    simp only [hA, hw.tsum_eq, add_sub_cancel_right] at h5
    exact h5.congr_fun fun i => by ring
  · refine (h3 ρ ?_).congr ?_
    · filter_upwards [γ.hasDensity_part hρ, ae_all_iff.2 hJp] with x h5 h6
      simpa only [h6] using h5
    · simp
  · rw [← hAB]
    exact h1 i hi

/-- **The real part of a density matrix** in a real potential has real orbitals, the same energy and
the same density. If the kinetic energy of `γ` is finite, then its kinetic energy is finite. -/
theorem exists_real {v : R3 → ℝ} (hv : InClosableClass ℝ v) {E : ℝ} (hE : γ.HasEnergy v E) :
    ∃ γ' : DensityMatrix ℝ N, γ'.HasEnergy v E ∧ (∀ ρ, γ.HasDensity ρ → γ'.HasDensity ρ) ∧
      ((∃ T, γ.HasKineticEnergy T) → ∃ T, γ'.HasKineticEnergy T) := by
  by_cases hT : ∃ T, γ.HasKineticEnergy T
  · obtain ⟨T, g, hg, hT⟩ := hT
    obtain ⟨W, _, _, _, K, hK, hKW, hin, hkin⟩ := exists_kineticSpace
    have hpart : ∀ j, HasH1Gradient (γ.part j) fun c x => γ.partCLM j (g (j.elim id id) c x) :=
      fun j => by
        by_cases hj : γ.occupation (j.elim id id) = 0
        · have h := HasH1Gradient.sum (f := fun (_ : Fin 0) (_ : R3) => (0 : ℝ))
            (g := fun _ _ _ => 0) ∅ (by simp)
          simpa only [γ.part_eq_zero hj, γ.partCLM_eq_zero hj, Finset.sum_empty, zero_apply] using h
        · exact (hg _ hj).clm _
    choose q hq using fun j => hKW _ _ (hpart j)
    have hqn : ∀ j, ‖q j‖ ^ 2 = (∫ x, γ.part j x ^ 2) +
        ∫ x, ∑ c, γ.partCLM j (g (j.elim id id) c x) ^ 2 := fun j => by
      rw [← real_inner_self_eq_norm_sq, hin (hpart j) (hpart j) (hq j) (hq j)]
      simp only [← sq]
    have hi : ∀ j, Integrable fun x => ∑ c, γ.partCLM j (g (j.elim id id) c x) ^ 2 := fun j =>
      integrable_finsetSum _ fun c _ => ((hpart j).memLp_gradient c).integrable_sq
    have hs : HasSum (fun j => ∫ x, ∑ c, γ.partCLM j (g (j.elim id id) c x) ^ 2) (2 * T) := by
      refine hasSum_of_add (fun j => integral_nonneg fun x => Finset.sum_nonneg fun c _ =>
        sq_nonneg _) ((hT.mul_left 2).congr_fun fun i => ?_)
      rw [← integral_add (hi _) (hi _)]
      simp only [← Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr, id, partCLM_sq_add,
        ← Finset.mul_sum, integral_const_mul]
      ring
    obtain ⟨γ', b, h1, h2, h3, h4⟩ := γ.exists_real_of_embedding hv hE K hK
      (by simpa only [hqn] using (γ.hasSum_integral_part_sq.add hs).summable) hq
    exact ⟨γ', h1, h2, fun _ => ⟨(∑' i, γ'.occupation i * ‖b i‖ ^ 2 - N) / 2,
      (hkin γ' b _ h3).2 (by convert h4.hasSum using 1; ring)⟩⟩
  · obtain ⟨γ', -, h1, h2, -, -⟩ := γ.exists_real_of_embedding hv hE (.id ℝ _)
      Function.injective_id (q := fun j => (γ.memLp_part j).toLp _) (by
        simpa only [← integral_norm_sq_eq_norm_toLp, Real.norm_eq_abs, sq_abs] using
          γ.hasSum_integral_part_sq.summable) fun j => (γ.memLp_part j).coeFn_toLp
    exact ⟨γ', h1, h2, fun h => absurd h hT⟩

end DensityMatrix

end MolecularGround
