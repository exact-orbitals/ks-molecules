module

public import MolecularGround.Analysis.Division
public import MolecularGround.Analysis.Exchange
public import MolecularGround.Proofs.ExponentDomain

/-!
# Contacts of the largest ball about zero

Let `D` be the distance from zero to the complement of an exponent domain `U`. A contact is a unit
vector `ω` with `D ω ∉ U`, that is `Touches U 0 ω`. All unit vectors near a contact that have the
same zero blocks are contacts (`exists_contact_near`). So every electron `j` has a contact in which
only `j` moves (`exists_single_contact`).
-/

open Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {U : Set (Config n)}

/-! ## Blocks -/

lemma add_smul_self (s : ℝ) (x : R3) : x + s • x = (1 + s) • x := by module

/-- A positive lower bound for all blocks that are not zero. -/
lemma exists_le_norm_pos (x : Config n) : ∃ η > 0, ∀ j, pos x j ≠ 0 → η ≤ ‖pos x j‖ := by
  have h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j, pos x j ≠ 0 → η ≤ ‖pos x j‖ := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : pos x j = 0
    · exact .of_forall fun η h => absurd hj h
    · filter_upwards [Ioc_mem_nhdsGT (norm_pos_iff.2 hj)] with η hη _ using hη.2
  obtain ⟨η, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1⟩

namespace IsExponentDomain

variable (h : IsExponentDomain U)

include h

omit h in
lemma mem_of_norm_lt {c : Config n} (hc : ‖c‖ < bdist U 0) : c ∈ U :=
  ball_bdist_subset 0 (by simpa using hc)

/-- Near a contact `D ω` the largest ball about `c` touches in the radial direction, or in a
direction in which an electron does not move that moves in `c` but not in `ω`. -/
lemma radial_or_of_near {ω c : Config n} (hω : Touches U 0 ω) (hc : c ∈ U) {η : ℝ}
    (hη : 0 < η) (hη' : ∀ j, pos ω j ≠ 0 → η ≤ ‖pos ω j‖)
    (h1 : 4 * ‖bdist U 0 • ω - c‖ < bdist U 0 * η ^ 2) (h2 : ‖bdist U 0 • ω - c‖ < bdist U 0) :
    Touches U c (‖c‖⁻¹ • c) ∨
      ∃ ν, Touches U c ν ∧ ∃ j, pos c j ≠ 0 ∧ pos ω j = 0 ∧ pos ν j = 0 := by
  have hD := h.bdist_pos h.zero_mem
  refine (h.radial_or hc fun ν hν => ?_).imp_right fun ⟨ν, hν, j, h3, h4⟩ => ⟨ν, hν, j, h3, ?_, h4⟩
  · linarith [(h.near_contact hω hc hν).1]
  · by_contra h5
    have h6 : η ≤ ‖ν - ω‖ := by
      refine (hη' j h5).trans ?_
      have := norm_pos_le (ν - ω) j
      rwa [pos_sub, h4, zero_sub, norm_neg] at this
    have h7 := (h.near_contact hω hc hν).2
    have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le h6 2) hD.le
    linarith

omit h in
/-- A radial normal at `c` gives a contact, unless `|c| + dist(c, ∂U)` is larger than `D`. -/
lemma contact_of_radial {c : Config n} (hc : c ≠ 0) (h1 : Touches U c (‖c‖⁻¹ • c))
    (h2 : ‖c‖ + bdist U c ≤ bdist U 0) : Touches U 0 (‖c‖⁻¹ • c) := by
  have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have h3 : c + bdist U c • ‖c‖⁻¹ • c = (‖c‖ + bdist U c) • ‖c‖⁻¹ • c := by
    rw [add_smul, smul_inv_smul₀ hc0]
  have h4 := h1.2
  rw [h3] at h4
  have h5 : bdist U 0 ≤ ‖c‖ + bdist U c := by
    by_contra h6
    push Not at h6
    refine h4 (mem_of_norm_lt ?_)
    have h7 : 0 ≤ ‖c‖ + bdist U c := add_nonneg (norm_nonneg _) Metric.infDist_nonneg
    rwa [norm_smul, h1.1, mul_one, Real.norm_of_nonneg h7]
  rw [le_antisymm h2 h5] at h4
  exact ⟨h1.1, by rwa [zero_add]⟩

/-- The unit vectors near a contact with the same zero blocks are contacts. -/
lemma exists_contact_near {ω : Config n} (hω : Touches U 0 ω) : ∃ ε > 0, ∀ ω' : Config n,
    ‖ω'‖ = 1 → ‖ω' - ω‖ < ε → (∀ j, pos ω j = 0 → pos ω' j = 0) → Touches U 0 ω' := by
  obtain ⟨η, hη, hη'⟩ := exists_le_norm_pos ω
  set D := bdist U 0 with hDdef
  have hD : 0 < D := h.bdist_pos h.zero_mem
  have hη1 : η ≤ 1 := by
    obtain ⟨j, hj⟩ := exists_pos_ne_zero (x := ω) (by rintro rfl; simpa using hω.1)
    exact (hη' j hj).trans ((norm_pos_le ω j).trans hω.1.le)
  set δ := η ^ 2 / 16 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 16 := by rw [hδ]; nlinarith
  refine ⟨δ, hδ0, fun ω' h1 h2 h3 => ?_⟩
  set r := (1 - δ) * D with hr
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (by linarith) hD
  have hrD : r < D := by rw [hr]; nlinarith
  have h4 : ∀ s ∈ Set.Icc (0 : ℝ) 1, r • ω + s • r • (ω' - ω) ∈ U ∧
      r / 2 ≤ ‖r • ω + s • r • (ω' - ω)‖ ∧
      Touches U (r • ω + s • r • (ω' - ω)) (‖r • ω + s • r • (ω' - ω)‖⁻¹ •
        (r • ω + s • r • (ω' - ω))) := by
    intro s hs
    set c := r • ω + s • r • (ω' - ω) with hc
    have h5 : ‖s • r • (ω' - ω)‖ ≤ r * δ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hr0.le]
      have := mul_le_mul_of_nonneg_left h2.le hr0.le
      exact (mul_le_of_le_one_left (by positivity) hs.2).trans this
    have h6 : ‖c‖ ≤ r := by
      have h7 : c = r • ((1 - s) • ω + s • ω') := by rw [hc]; module
      rw [h7, norm_smul, Real.norm_of_nonneg hr0.le]
      refine mul_le_of_le_one_right hr0.le ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, hω.1, h1, Real.norm_of_nonneg hs.1,
        Real.norm_of_nonneg (by linarith [hs.2])]
      linarith
    have h7 : r / 2 ≤ ‖c‖ := by
      have h8 : ‖r • ω‖ ≤ ‖c‖ + ‖s • r • (ω' - ω)‖ := by
        have := norm_sub_le c (s • r • (ω' - ω))
        rwa [hc, add_sub_cancel_right, ← hc] at this
      rw [norm_smul, hω.1, mul_one, Real.norm_of_nonneg hr0.le] at h8
      nlinarith
    have h8 : ‖D • ω - c‖ ≤ 2 * δ * D := by
      have h9 : D • ω - c = (δ * D) • ω - s • r • (ω' - ω) := by rw [hc, hr]; module
      rw [h9]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hω.1, mul_one, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have hcU : c ∈ U := mem_of_norm_lt (h6.trans_lt hrD)
    refine ⟨hcU, h7, (h.radial_or_of_near hω hcU hη hη' ?_ ?_).resolve_right ?_⟩
    · have h9 : 4 * (2 * δ * D) = D * η ^ 2 / 2 := by rw [hδ]; ring
      have : 0 < D * η ^ 2 := by positivity
      linarith
    · nlinarith
    · rintro ⟨ν, -, j, h9, h10, -⟩
      exact h9 (by rw [hc, pos_add, pos_smul, pos_smul, pos_smul, pos_sub, h10, h3 j h10]; simp)
  have h5 := h.eq_of_radial_segment zero_le_one (half_pos hr0) h4
  have h6 : r • ω + (1 : ℝ) • r • (ω' - ω) = r • ω' := by module
  have h7 := (h4 1 ⟨zero_le_one, le_rfl⟩).2.2
  have h8 : ‖r • ω'‖ = r := by rw [norm_smul, h1, mul_one, Real.norm_of_nonneg hr0.le]
  have h9 : ‖r • ω‖ = r := by rw [norm_smul, hω.1, mul_one, Real.norm_of_nonneg hr0.le]
  rw [zero_smul, add_zero, h6, h8, h9] at h5
  rw [h6] at h7
  have h10 : bdist U (r • ω) ≤ δ * D := by
    refine (bdist_le (by simpa using hω.2)).trans_eq ?_
    rw [← hDdef, ← sub_smul, norm_smul, hω.1, mul_one, hr, Real.norm_of_nonneg (by nlinarith)]
    ring
  have h11 := contact_of_radial (by rw [← norm_ne_zero_iff, h8]; exact hr0.ne') h7 (by
    rw [h8, h5, ← hDdef]
    linarith)
  rwa [h8, inv_smul_smul₀ hr0.ne'] at h11

lemma exists_contact : ∃ ω, Touches U 0 ω := by
  obtain ⟨y, hy, h1⟩ := h.isOpen.isClosed_compl.exists_infDist_eq_dist h.compl_nonempty 0
  have hD := h.bdist_pos h.zero_mem
  have h2 : bdist U 0 = ‖y‖ := by rw [bdist, h1, dist_zero_left]
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h2 ▸ hD.ne')]
  · rwa [h2, zero_add, smul_inv_smul₀ (h2 ▸ hD.ne')]

omit h in
lemma isClosed_contacts (hU : IsOpen U) : IsClosed {ω | Touches U 0 ω} := by
  refine (isClosed_eq continuous_norm continuous_const).inter (hU.isClosed_compl.preimage
    (f := fun ω : Config n => 0 + bdist U 0 • ω) (by fun_prop))

omit h in
lemma isCompact_contacts (hU : IsOpen U) : IsCompact {ω | Touches U 0 ω} :=
  (isCompact_sphere (0 : Config n) 1).of_isClosed_subset (isClosed_contacts hU)
    fun ω hω => by simpa using hω.1

lemma contact_permute (π : Equiv.Perm (Fin n)) {ω : Config n} (hω : Touches U 0 ω) :
    Touches U 0 (permute π ω) := by
  refine ⟨by rw [← permuteL_apply, LinearIsometryEquiv.norm_map, hω.1], fun h1 => hω.2 ?_⟩
  have h2 := h.permute_mem π⁻¹ _ h1
  have h3 : permute π⁻¹ (0 + bdist U 0 • permute π ω) = 0 + bdist U 0 • ω := by
    ext p
    simp [permute]
  rwa [h3] at h2

/-- Every electron has a contact in which it moves alone. -/
lemma exists_single_contact (j : Fin n) : ∃ ω, Touches U 0 ω ∧ ∀ i, i ≠ j → pos ω i = 0 := by
  obtain ⟨ω₁, h1⟩ := h.exists_contact
  obtain ⟨k, hk⟩ := exists_pos_ne_zero (x := ω₁) (by rintro rfl; simpa using h1.1)
  obtain ⟨ω, hω, hmax⟩ := (isCompact_contacts h.isOpen).exists_isMaxOn ⟨ω₁, h1⟩
    (continuous_pos k).norm.continuousOn
  have hω : Touches U 0 ω := hω
  set a := ‖pos ω k‖ with ha
  have ha0 : 0 < a := (norm_pos_iff.2 hk).trans_le (hmax h1)
  have h2 : ∀ i, i ≠ k → pos ω i = 0 := by
    intro i hi
    by_contra h3
    have ha1 : a ^ 2 < 1 := by
      have h4 : ‖pos ω k‖ ^ 2 + ‖pos ω i‖ ^ 2 ≤ ‖ω‖ ^ 2 := by
        rw [← sum_norm_pos_sq ω, ← Finset.sum_pair (f := fun j => ‖pos ω j‖ ^ 2) hi.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      rw [hω.1, one_pow] at h4
      have : 0 < ‖pos ω i‖ ^ 2 := by have := norm_pos_iff.2 h3; positivity
      linarith
    obtain ⟨ε, hε, h4⟩ := h.exists_contact_near hω
    set v : ℝ → Config n := fun s => ω + s • block k ω with hv
    have hvc : Continuous v := by fun_prop
    have hv0 : v 0 = ω := by simp [hv]
    have h5 : Tendsto (fun s => ‖‖v s‖⁻¹ • v s - ω‖) (𝓝 0) (𝓝 0) := by
      have h6 : ContinuousAt (fun s => ‖‖v s‖⁻¹ • v s - ω‖) 0 := by
        refine (((hvc.norm.continuousAt.inv₀ ?_).smul hvc.continuousAt).sub
          continuousAt_const).norm
        rw [hv0, hω.1]
        exact one_ne_zero
      have h7 := h6.tendsto
      simpa [hv0, hω.1] using h7
    have h6 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖‖v s‖⁻¹ • v s - ω‖ < ε :=
      (h5.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h7, hs⟩ := (h6.and self_mem_nhdsWithin).exists
    have hs : 0 < s := hs
    have h8 : ‖v s‖ ^ 2 = 1 + (2 * s + s ^ 2) * a ^ 2 := by
      have h9 : ∀ i, ‖pos (v s) i‖ ^ 2 = ‖pos ω i‖ ^ 2 +
          if i = k then (2 * s + s ^ 2) * a ^ 2 else 0 := by
        intro i
        rw [hv, pos_add, pos_smul]
        split_ifs with hik
        · subst hik
          rw [pos_block_self, add_smul_self, norm_smul, mul_pow,
            Real.norm_of_nonneg (by positivity)]
          ring
        · rw [pos_block_of_ne hik, smul_zero, add_zero, add_zero]
      rw [← sum_norm_pos_sq, Finset.sum_congr rfl fun i _ => h9 i, Finset.sum_add_distrib,
        sum_norm_pos_sq, hω.1]
      simp
    have h9 : 0 < ‖v s‖ := by
      refine norm_pos_iff.2 fun h9 => ?_
      rw [h9, norm_zero] at h8
      have : 0 ≤ (2 * s + s ^ 2) * a ^ 2 := by positivity
      norm_num at h8
      linarith
    have h10 := hmax (h4 (‖v s‖⁻¹ • v s) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h9.ne']) h7 fun i hi' => by
        have hik : i ≠ k := by
          rintro rfl
          exact ha0.ne' (by rw [ha, hi', norm_zero])
        rw [pos_smul, hv, pos_add, pos_smul, pos_block_of_ne hik, hi']
        simp)
    have h11 : ‖pos (‖v s‖⁻¹ • v s) k‖ = ‖v s‖⁻¹ * ((1 + s) * a) := by
      rw [pos_smul, hv, pos_add, pos_smul, pos_block_self, add_smul_self, norm_smul, norm_smul,
        norm_inv, norm_norm, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + s)]
    simp only [Set.mem_ofPred_eq, h11] at h10
    rw [inv_mul_le_iff₀ h9, mul_le_mul_iff_left₀ ha0] at h10
    have h12 := pow_le_pow_left₀ (by positivity) h10 2
    rw [h8] at h12
    have : 0 < (2 * s + s ^ 2) * (1 - a ^ 2) := mul_pos (by positivity) (by linarith)
    nlinarith
  refine ⟨permute (Equiv.swap k j) ω, h.contact_permute _ hω, fun i hi => ?_⟩
  rw [pos_permute]
  exact h2 _ fun h3 => hi (by simpa using congrArg (Equiv.swap k j) h3)

end IsExponentDomain

end MolecularGround
