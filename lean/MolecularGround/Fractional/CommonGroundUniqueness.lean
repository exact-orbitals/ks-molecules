module

public import MolecularGround.Fractional.FiniteRankChanges
public import MolecularGround.Fractional.GroundTransfer
public import MolecularGround.Proofs.PotentialUnique

/-!
# Uniqueness on a common occupied block

For both potentials use the same finite set of fully occupied orbitals plus
one strictly positive orbital. The two block equations differ by multiplication
by the potential difference. No choice of a common eigenbasis is required.
-/

open Filter MeasureTheory Topology UniformSpace
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround.Fractional

namespace DensityMatrix

variable {N : ℝ} (γ : DensityMatrix ℝ N) (d : RealFormData) {i : ℕ}

/-- An orbital in the domain of the closed form as a vector of the completed form space. -/
private lemma exists_orbital_vector (hi : γ.occupation i ≠ 0) {E : ℝ}
    (h : HasClosedFormValue d.v (γ.orbital i) E) : ∃ y : Completion d.Test,
      d.formEmbed y = (γ.memLp i hi).toLp (γ.orbital i) ∧ ‖y‖ ^ 2 = E + d.shift := by
  obtain ⟨y, h1, -⟩ := d.domain_of_closureValue (γ.memLp i hi) h
  have h2 := γ.integral_norm_sq_orbital hi
  simp only [Real.norm_eq_abs, sq_abs] at h2
  exact ⟨y, h1, by rw [d.norm_sq_of_closureValue _ h h1, h2, mul_one]⟩

/-- The value of the closed form at an orbital from its vector. -/
private lemma hasClosedFormValue_orbital (hi : γ.occupation i ≠ 0) {y : Completion d.Test}
    (hy : d.formEmbed y =ᵐ[volume] γ.orbital i) :
    HasClosedFormValue d.v (γ.orbital i) (‖y‖ ^ 2 - d.shift) := by
  have h := d.closureValue_of_domain (γ.memLp i hi)
    (Lp.ext (hy.trans (γ.memLp i hi).coeFn_toLp.symm))
  rwa [← integral_norm_sq_eq_norm_toLp, γ.integral_norm_sq_orbital hi, mul_one] at h

/-- The invariant block is prescribed by the occupations, so different potentials
yield equations on the same finite set. -/
theorem IsGround.block_on {γ : DensityMatrix ℝ N} (d : RealFormData)
    (hG : γ.IsGround d.v) {F : Finset ℕ} (hF : ∀ j, j ∈ F ↔ γ.occupation j = 2)
    {i₀ : ℕ} (h0 : γ.occupation i₀ ≠ 0) :
    ∃ y : ℕ → Completion d.Test,
      (∀ i, γ.occupation i ≠ 0 → d.formEmbed (y i) =ᵐ[volume] γ.orbital i) ∧
      ∀ i ∈ insert i₀ F, ∀ a,
        ⟪y i, a⟫_ℝ = ∑ j ∈ insert i₀ F, ⟪d.formEmbed a, d.formEmbed (y j)⟫_ℝ * ⟪y i, y j⟫_ℝ := by
  obtain ⟨E, ⟨e, he, hE⟩, hmin⟩ := hG
  choose! y hy hye using fun i hi => γ.exists_orbital_vector d hi (he i hi)
  have hy' : ∀ i, γ.occupation i ≠ 0 → d.formEmbed (y i) =ᵐ[volume] γ.orbital i := fun i hi =>
    hy i hi ▸ (γ.memLp i hi).coeFn_toLp
  have hS : HasSum (fun i => γ.occupation i * ‖y i‖ ^ 2) (E + d.shift * N) := by
    refine (hE.add (γ.trace.mul_left d.shift)).congr_fun fun i => ?_
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · rw [hye i hi]
      ring
  have h : IsFiniteRankMinimizer d.formEmbed.toLinearMap y γ.occupation F
      (innerₗ (Completion d.Test)) :=
    { nonneg := γ.occupation_nonneg
      le_two := γ.occupation_le_two
      summable := γ.trace.summable
      mem_iff := hF
      orthonormal := fun i j hi hj => by
        rw [← γ.orthonormal i j hi hj]
        exact inner_eq_integral_of_ae (hy' i hi) (hy' j hj)
      symm := fun a b => real_inner_comm b a
      minimal := fun m a b hab hcap => by
        change ∑ k, ⟪d.formEmbed (a k), d.formEmbed (b k)⟫_ℝ = 0 at hab
        obtain ⟨η, z, hz, hzS, -⟩ := γ.exists_densityMatrix_add_form d.formEmbed
          d.formEmbed_injective hy' hS (M := N) (by rw [hab]; ring) hcap
        have h1 := hmin η _ ⟨_, fun i hi => η.hasClosedFormValue_orbital d hi (hz i hi),
          (hzS.sub (η.trace.mul_left d.shift)).congr_fun fun i => by ring⟩
        simp only [innerₗ_apply_apply]
        linarith }
  refine ⟨y, hy', fun i hi a => ?_⟩
  have h1 := h.block_equation h0 hi a
  simp only [innerₗ_apply_apply, real_inner_comm (y i)] at h1
  exact h1

end DensityMatrix

private lemma block_test (d : RealFormData) {G : Finset ℕ}
    {y : ℕ → Completion d.Test} {p : ℕ → R3 → ℝ}
    (hy : ∀ j ∈ G, d.formEmbed (y j) =ᵐ[volume] p j)
    (i : G) (he : ∀ a, ⟪y i, a⟫_ℝ =
      ∑ j ∈ G, ⟪d.formEmbed a, d.formEmbed (y j)⟫_ℝ * ⟪y i, y j⟫_ℝ)
    {g : Fin 3 → R3 → ℝ} (hl : IsLocalH1 Set.univ (p i) g)
    {a : R3 → ℝ} (ha : IsTest a) :
    1 / 2 * (∫ x, ∑ k, partialDeriv k a x * g k x) + (∫ x, d.v x * (a x * p i x)) =
      ∑ j : G, (⟪y i, y j⟫_ℝ - if i = j then d.shift else 0) * ∫ x, a x * p j x := by
  let t : d.Test := ⟨a, ha⟩
  have h1 := he (t : Completion d.Test)
  rw [d.inner_test hl (hy i i.2)] at h1
  have h2 := (integral_formDensity d.locallyIntegrable (-d.shift)
    (IsLocalH1.of_contDiff ha.smooth) ha.compact hl).2.symm.trans h1
  have h3 : ∀ j ∈ G, ⟪d.formEmbed (t : Completion d.Test), d.formEmbed (y j)⟫_ℝ =
      ∫ x, a x * p j x := fun j hj => by
    rw [d.formEmbed_coe, inner_eq_integral_of_ae (d.testEmbedding_ae t) (hy j hj)]
    simp only [Real.inner_apply]
    rfl
  rw [Finset.sum_congr rfl fun j hj => by rw [h3 j hj], ← Finset.sum_coe_sort] at h2
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_comm ⟪_, _⟫_ℝ]
  linarith

/-- A common real minimizer with continuous occupied representatives and a
nowhere-zero occupied orbital determines the potential up to one constant. -/
theorem unique_of_common_ground {N T : ℝ} {v w : R3 → ℝ} {γ : DensityMatrix ℝ N}
    (hv : InClosableClass ℝ v) (hw : InClosableClass ℝ w)
    (hV : γ.IsGround v) (hW : γ.IsGround w) (hT : γ.HasKineticEnergy T)
    {p : ℕ → R3 → ℝ} (hp : ∀ i, γ.occupation i ≠ 0 →
      Continuous (p i) ∧ p i =ᵐ[volume] γ.orbital i)
    {i₀ : ℕ} (h0 : γ.occupation i₀ ≠ 0) (hz : ∀ x, p i₀ x ≠ 0) :
    ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c := by
  obtain ⟨g, hg, -⟩ := hT
  have hF : {i | γ.occupation i = 2}.Finite :=
    (γ.trace.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds two_pos)).subset
      fun i (hi : _ = _) => by simp [hi]
  let G := insert i₀ hF.toFinset
  have ho : ∀ i ∈ G, γ.occupation i ≠ 0 := fun i hi =>
    (Finset.mem_insert.1 hi).elim (fun e => e ▸ h0) fun h => by
      have he : γ.occupation i = 2 := hF.mem_toFinset.mp h
      simp [he]
  let d := formDataOfInC2 v hv
  let e := formDataOfInC2 w hw
  obtain ⟨y, hy, ey⟩ := DensityMatrix.IsGround.block_on d hV
    (F := hF.toFinset) (fun _ => hF.mem_toFinset) h0
  obtain ⟨z, hZ, ez⟩ := DensityMatrix.IsGround.block_on e hW
    (F := hF.toFinset) (fun _ => hF.mem_toFinset) h0
  let M : Matrix G G ℝ := fun i j =>
    (⟪z i, z j⟫_ℝ - if i = j then e.shift else 0) -
    (⟪y i, y j⟫_ℝ - if i = j then d.shift else 0)
  have hc : ∀ i : G, Continuous (p i) := fun i => (hp i (ho i i.2)).1
  have hwv : LocallyIntegrable (fun x => w x - v x) volume :=
    hw.locallyIntegrable.sub hv.locallyIntegrable
  suffices hM : ∀ i : G, ∀ᵐ x, (w x - v x) * p i x = ∑ j, M i j * p j x by
    obtain ⟨c, hc'⟩ := ae_const_of_mul M hc ⟨i₀, Finset.mem_insert_self _ _⟩ hz hM
    exact ⟨c, hc'.mono fun x hx => by linarith⟩
  intro i
  have hi := ho i i.2
  refine ae_eq_of_integral_contDiff_smul_eq (hwv.mul_continuous (hc i))
    (continuous_finsetSum _ fun (j : G) _ => continuous_const.mul (hc j)).locallyIntegrable
    fun a ha hca => ?_
  have hl := IsLocalH1.of_hasH1Gradient ((hg i hi).congr_ae (hp i hi).2)
    (LocallyMemLp.of_continuousOn (hc i).continuousOn (Ω := Set.univ))
  have hat : IsTest a := ⟨ha, hca⟩
  have ev := block_test d (y := y) (p := p)
    (fun j hj => (hy j (ho j hj)).trans (hp j (ho j hj)).2.symm) i (ey i i.2) hl hat
  have ew := block_test e (y := z) (p := p)
    (fun j hj => (hZ j (ho j hj)).trans (hp j (ho j hj)).2.symm) i (ez i i.2) hl hat
  have hm := ((IsLocalH1.of_contDiff ha).mul isOpen_univ hl).memLp_top hca.mul_right
  have hsub := integral_sub (integrable_mul_of_bounded hw.locallyIntegrable hm hca.mul_right)
    (integrable_mul_of_bounded hv.locallyIntegrable hm hca.mul_right)
  have hI : ∀ j : G, Integrable fun x => M i j * (a x * p j x) := fun j =>
    ((hc j).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ha.continuous hca).const_mul (M i j)
  calc
    _ = (∫ x, w x * (a x * p i x)) - ∫ x, v x * (a x * p i x) := by
      rw [← hsub]
      congr 1
      ext x
      simp only [smul_eq_mul]
      ring
    _ = ∑ j : G, M i j * ∫ x, a x * p j x := by
      simp only [M, sub_mul, Finset.sum_sub_distrib] at ev ew ⊢
      change (∫ x, e.v x * (a x * p i x)) - (∫ x, d.v x * (a x * p i x)) = _
      linarith
    _ = _ := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => hI j]
      simp only [smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem commonGroundUniqueness : CommonGroundUniqueness := by
  intro N T ρ v w γ hX hreg hw hW
  obtain ⟨p, hp, i₀, h0, hz⟩ := hreg
  exact unique_of_common_ground hX.closable_real ((inClosableClass_complex_iff_real w).mp hw)
    hX.ground_real hW hX.least.2.1 (p := p)
    hp h0 hz

end MolecularGround.Fractional
