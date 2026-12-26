module

public import MolecularGround.Analysis.SourceRatio

/-!
# Nuclei on one line

If the parts of the source with `η^{b+1}` and with `η^b t` are proportional, then `2 t(Rₐ)` is one
multiple of `ξ(Rₐ)` for all nuclei `Rₐ ≠ 0`, provided that the numbers `ξ(Rₐ) / |Rₐ|²` are distinct
(`HasNucleusExpansion.eq_mul_of_ratio`). Then all nuclei lie on one line through the origin
(`HasNucleusExpansion.exists_line`). The conditions hold for almost every normal vector
(`Molecule.exists_generic_normal`).
-/

open MeasureTheory Filter Topology Set

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {mol : Molecule} {S : R3 → ℂ}
  {cb : ℕ → ℝ}

/-- A vector with `ξ = 0` is a multiple of `n`. -/
lemma Frame.eq_smul_of_ξ_eq_zero {y : R3} (h : 𝓕.ξ y = 0) : y = inner ℝ 𝓕.n y • 𝓕.n := by
  rw [𝓕.ξ_eq] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at h1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at h2
  conv_lhs => rw [← 𝓕.basis.sum_repr y]
  simp [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, 𝓕.basis_apply, h1, h2]

/-- The conditions on the normal vector. -/
structure IsGenericNormal (mol : Molecule) (n : R3) : Prop where
  inner_ne_zero : ∀ a ∈ mol.others, inner ℝ n (mol.position a) ≠ 0
  not_parallel : ∀ a ∈ mol.others, ∀ c : ℝ, mol.position a ≠ c • n
  not_parallel_sub : ∀ a ∈ mol.others, ∀ a' ∈ mol.others, a ≠ a' → ∀ c : ℝ,
    (‖mol.position a‖ ^ 2)⁻¹ • mol.position a - (‖mol.position a'‖ ^ 2)⁻¹ • mol.position a' ≠ c • n

lemma exists_notMem_submodule {ι : Type*} [Finite ι] {V : ι → Submodule ℝ R3} (hV : ∀ i, V i ≠ ⊤)
    {𝒪 : Set R3} (h𝒪 : IsOpen 𝒪) (h : 𝒪.Nonempty) : ∃ n ∈ 𝒪, ∀ i, n ∉ V i := by
  by_contra! h1
  have h2 : volume 𝒪 ≤ 0 := by
    refine (measure_mono (t := ⋃ i, (V i : Set R3)) fun n hn => mem_iUnion.2 (h1 n hn)).trans ?_
    exact (measure_iUnion_null fun i => Measure.addHaar_submodule volume (V i) (hV i)).le
  exact (h𝒪.measure_pos volume h).not_ge h2

lemma span_singleton_ne_top (x : R3) : Submodule.span ℝ {x} ≠ ⊤ := fun h => by
  have h1 := finrank_span_le_card (R := ℝ) ({x} : Set R3)
  rw [h, finrank_top] at h1
  simp at h1

lemma orthogonal_ne_top {x : R3} (hx : x ≠ 0) : (Submodule.span ℝ {x})ᗮ ≠ ⊤ := fun h => by
  have h1 : x ∈ (Submodule.span ℝ {x})ᗮ := h ▸ Submodule.mem_top
  exact hx (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1))

/-- Almost every normal vector is generic. -/
theorem Molecule.exists_generic_normal (mol : Molecule) {𝒪 : Set R3} (h𝒪 : IsOpen 𝒪)
    (h : 𝒪.Nonempty) : ∃ n ∈ 𝒪, IsGenericNormal mol n := by
  classical
  set D : Fin mol.numNuclei × Fin mol.numNuclei → R3 := fun p =>
    (‖mol.position p.1‖ ^ 2)⁻¹ • mol.position p.1 - (‖mol.position p.2‖ ^ 2)⁻¹ • mol.position p.2
  obtain ⟨n, hn, h1⟩ := exists_notMem_submodule
    (ι := (Fin mol.numNuclei × Fin mol.numNuclei) ⊕ (Fin mol.numNuclei ⊕ mol.others))
    (V := Sum.elim (fun p => Submodule.span ℝ {D p}) (Sum.elim
      (fun a => Submodule.span ℝ {mol.position a})
      fun a => (Submodule.span ℝ {mol.position a})ᗮ)) (by
      rintro (p | a | a)
      · exact span_singleton_ne_top _
      · exact span_singleton_ne_top _
      · exact orthogonal_ne_top (Finset.mem_filter.1 a.2).2) h𝒪 h
  have key : ∀ {x : R3}, x ≠ 0 → n ∉ Submodule.span ℝ {x} → ∀ c : ℝ, x ≠ c • n := by
    intro x hx hnx c hc
    have hc0 : c ≠ 0 := fun h0 => hx (by rw [hc, h0, zero_smul])
    exact hnx (Submodule.mem_span_singleton.2 ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]⟩)
  refine ⟨n, hn, fun a ha h2 => ?_, fun a ha => ?_, fun a ha a' ha' haa' => ?_⟩
  · refine h1 (.inr (.inr ⟨a, ha⟩)) ?_
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 h2
  · exact key (Finset.mem_filter.1 ha).2 (h1 (.inr (.inl a)))
  · refine key (fun h2 => haa' (mol.position_injective ?_)) (h1 (.inl (a, a')))
    have ha0 := norm_pos_iff.2 (Finset.mem_filter.1 ha).2
    have ha0' := norm_pos_iff.2 (Finset.mem_filter.1 ha').2
    have h3 := sub_eq_zero.1 h2
    have h4 := congrArg norm h3
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h4
    have h5 : ‖mol.position a‖ = ‖mol.position a'‖ := by
      field_simp at h4
      linarith
    rw [h5] at h3
    exact smul_right_injective R3 (inv_ne_zero (pow_ne_zero 2 ha0'.ne')) h3

/-- **The nuclei see one ratio.** -/
theorem HasNucleusExpansion.eq_mul_of_ratio (hE : HasNucleusExpansion mol 𝓕 r V v S w cb)
    {n : R3} (hn : IsGenericNormal mol n) {ν : ℝ} (hν : 𝓕.n = ν • n) {c : ℂ}
    (hc : ∀ b, w 0 b 1 = c * ((b + 1) * w 0 (b + 1) 0)) {a : Fin mol.numNuclei}
    (ha : a ∈ mol.others) : 2 * 𝓕.t (mol.position a) = c * 𝓕.ξ (mol.position a) := by
  classical
  set μ : Fin mol.numNuclei → ℂ := fun a =>
    𝓕.ξ (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ) with hμ
  have h0 : ∀ a ∈ mol.others, ((‖mol.position a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun a ha => by
    exact_mod_cast (pow_pos (norm_pos_iff.2 (Finset.mem_filter.1 ha).2) 2).ne'
  have hμ0 : ∀ a ∈ mol.others, μ a ≠ 0 := fun a ha => div_ne_zero (fun h => by
    have h1 := 𝓕.eq_smul_of_ξ_eq_zero h
    rw [hν, smul_smul] at h1
    rw [← hν] at h1
    exact hn.not_parallel a ha _ h1) (h0 a ha)
  have hinj : ∀ a ∈ mol.others, ∀ a' ∈ mol.others, μ a = μ a' → a = a' := fun a ha a' ha' h => by
    by_contra haa'
    have h1 : 𝓕.ξ ((‖mol.position a‖ ^ 2)⁻¹ • mol.position a -
        (‖mol.position a'‖ ^ 2)⁻¹ • mol.position a') = 0 := by
      rw [Frame.ξ, linearForm_sub, linearForm_smul, linearForm_smul, sub_eq_zero]
      simp only [hμ, div_eq_inv_mul] at h
      rw [Complex.ofReal_inv, Complex.ofReal_inv]
      exact h
    have h2 := 𝓕.eq_smul_of_ξ_eq_zero h1
    rw [hν, smul_smul, ← hν] at h2
    exact hn.not_parallel_sub a ha a' ha' haa' _ h2
  have h1 := sum_eq_zero_of_powers mol.others (fun a => (mol.charge a : ℂ) * ‖mol.position a‖⁻¹ *
    (2 * 𝓕.t (mol.position a) / (‖mol.position a‖ ^ 2 : ℝ) - c * μ a)) μ 1 (fun m hm => by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h2 := hc b
      rw [hE.coeff_one, hE.coeff_zero] at h2
      have h3 : (((b : ℂ) + 1) * cb (b + 1)) ≠ 0 := mul_ne_zero (by exact_mod_cast b.succ_ne_zero)
        (by exact_mod_cast (hE.pos _).ne')
      refine (mul_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h2))).resolve_left h3
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hμ]
      ring) (hμ0 a ha)
  have h2 : Finset.filter (fun a' => μ a' = μ a) mol.others = {a} := by
    ext a'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hinj a' h.1 a ha h.2, by rintro rfl; exact ⟨ha, rfl⟩⟩
  rw [h2, Finset.sum_singleton] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero
    (by exact_mod_cast (mol.charge_pos a).ne')
    (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.2 (Finset.mem_filter.1 ha).2)))
  have h4 := h0 a ha
  simp only [hμ] at h3
  field_simp at h3
  rw [mul_zero] at h3
  exact sub_eq_zero.1 h3

/-- **All nuclei lie on one line through the origin.** -/
theorem HasNucleusExpansion.exists_line (hE : HasNucleusExpansion mol 𝓕 r V v S w cb)
    {n : R3} (hn : IsGenericNormal mol n) {ν : ℝ} (hν0 : ν ≠ 0) (hν : 𝓕.n = ν • n) {c : ℂ}
    (hc : ∀ b, w 0 b 1 = c * ((b + 1) * w 0 (b + 1) 0)) {a : Fin mol.numNuclei}
    (ha : a ∈ mol.others) (a' : Fin mol.numNuclei) :
    ∃ s : ℝ, mol.position a' = s • mol.position a := by
  by_cases ha' : a' ∈ mol.others
  · have ht : inner ℝ 𝓕.n (mol.position a) ≠ 0 := by
      rw [hν, real_inner_smul_left]
      exact mul_ne_zero hν0 (hn.inner_ne_zero a ha)
    set s := inner ℝ 𝓕.n (mol.position a') / inner ℝ 𝓕.n (mol.position a) with hs
    refine ⟨s, sub_eq_zero.1 ?_⟩
    have h1 := hE.eq_mul_of_ratio hn hν hc ha
    have h2 := hE.eq_mul_of_ratio hn hν hc ha'
    have ht' : 𝓕.t (mol.position a) ≠ 0 := by rw [𝓕.t_eq]; exact_mod_cast ht
    have hc0 : c ≠ 0 := fun h0 => ht' (by simpa [h0] using h1)
    have h3 : 𝓕.t (mol.position a') = s * 𝓕.t (mol.position a) := by
      rw [𝓕.t_eq, 𝓕.t_eq, hs]
      exact_mod_cast (div_mul_cancel₀ _ ht).symm
    have h4 : 𝓕.ξ (mol.position a' - s • mol.position a) = 0 := by
      rw [Frame.ξ, linearForm_sub, linearForm_smul]
      refine mul_left_cancel₀ hc0 ?_
      change c * (𝓕.ξ _ - s * 𝓕.ξ _) = c * 0
      linear_combination 2 * h3 - h2 + s * h1
    rw [𝓕.eq_smul_of_ξ_eq_zero h4, inner_sub_right, real_inner_smul_right, hs,
      div_mul_cancel₀ _ ht, sub_self, zero_smul]
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    by_contra h
    exact ha' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

end MolecularGround
