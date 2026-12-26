module

public import MolecularGround.Analysis.ClosedGraph
public import MolecularGround.Analysis.LeadingCoefficient
public import MolecularGround.Analysis.MinimizerEquation
public import MolecularGround.Analysis.SystemTerms

/-!
# Properties of the coefficients

The coefficients of the series of a system are regular (`IsConeSystem.isRegular_toLog`). They have
the zeros of the functions (`IsConeSystem.vanishesWhen_vec`) and their symmetry under changes of
the electrons that stay (`IsConeSystem.vec_permute`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)}

lemma Decaying.sum_smul_ae {N : ℕ} (c : Fin N → ℂ) (z : Fin N → Decaying q) :
    (∑ j, c j • z j).toFun =ᵐ[volume] fun y => ∑ j, c j * (z j).toFun y := by
  filter_upwards [Decaying.sum_ae Finset.univ fun j => c j • z j,
    ae_all_iff.2 fun j => Decaying.smul_ae (c j) (z j)] with y h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => by rw [h2, Pi.smul_apply, smul_eq_mul]

/-- Values of a coefficient that agree almost everywhere are equal. -/
lemma SeriesCoefficient.toLog_value_eq {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ)
    {l l' : ℝ} {X X' : Config m} (h : C.toLog.value l X =ᵐ[volume] C.toLog.value l' X') :
    ∀ j, C.factor j l (‖X‖⁻¹ • X) = C.factor j l' (‖X'‖⁻¹ • X') := by
  have h1 : ∑ j, (C.factor j l (‖X‖⁻¹ • X) - C.factor j l' (‖X'‖⁻¹ • X')) • C.vec j = 0 := by
    refine Decaying.ext ((Decaying.sum_smul_ae _ _).trans ?_)
    filter_upwards [h, Decaying.zero_ae (q := q)] with y h2 h3
    rw [h3, Pi.zero_apply]
    simp only [toLog_value] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  exact fun j => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 C.indep _ h1 j)

/-! ## Symmetry -/

/-- The integral after a permutation. -/
lemma pairWith_permute {η : Config q → ℝ} (hη : IsTest η) (π : Equiv.Perm (Fin q))
    (z : Decaying q) :
    pairWith _ (isTest_permute π⁻¹ hη).memLp z = ∫ y, η y • z.toFun (permute π y) := by
  have hπ := measurePreserving_permute (n := q) π
  have h1 := L2Limit.integrable_smul (isTest_permute π⁻¹ hη).memLp z.memLp
  have h2 := integral_map hπ.aemeasurable (f := fun y => η (permute π⁻¹ y) • z.toFun y)
    (by rw [hπ.map_eq]; exact h1.aestronglyMeasurable)
  rw [hπ.map_eq] at h2
  rw [pairWith_apply, h2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h3 : permute π⁻¹ (permute π y) = y := by
    ext a
    simp [permute]
  simp only [h3]

/-- Symmetry, tested against functions of `y`. -/
lemma permute_ae_iff {π : Equiv.Perm (Fin q)} {ε : ℂ} {z : Decaying q} :
    (∀ᵐ y, z.toFun (permute π y) = ε * z.toFun y) ↔ ∀ η : Config q → ℝ, ∀ hη : IsTest η,
      pairWith _ (isTest_permute π⁻¹ hη).memLp z = ε * pairWith η hη.memLp z := by
  have h0 := z.memLp.comp_measurePreserving (measurePreserving_permute π)
  have h1 : ∀ η : Config q → ℝ, IsTest η → ε * ∫ y, η y • z.toFun y = ∫ y, η y • (ε * z.toFun y) :=
    fun η hη => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => mul_smul_comm _ _ _)
  constructor
  · intro h η hη
    rw [pairWith_permute hη, pairWith_apply, h1 η hη]
    exact integral_congr_ae (h.mono fun y hy => by simp only [hy])
  · intro h
    refine ae_eq_of_integral_contDiff_smul_eq (h0.locallyIntegrable (by norm_num))
      ((z.memLp.const_mul ε).locallyIntegrable (by norm_num)) fun η hη hη' => ?_
    have h2 := h η ⟨hη, hη'⟩
    rw [pairWith_permute ⟨hη, hη'⟩, pairWith_apply, h1 η ⟨hη, hη'⟩] at h2
    exact h2

namespace IsConeSystem

variable {e : Division n m q} {D L : ℝ} {mol : Molecule} {ι : Type} {grade : ι → ℕ}
  {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- The averages of a symmetric function are symmetric. -/
lemma family_permute {γ : Config m → ℝ} (hγ : IsConeExponent 𝒞 γ) {v : Config n → ℂ}
    (hv : e.IsAveraged 𝒞 v) {π : Equiv.Perm (Fin q)} {ε : ℂ}
    (h : ∀ᵐ x, v (e.join (e.leaving x) (permute π (e.staying x))) = ε * v x) (l : ℝ)
    (a : OpenTest 𝒞) :
    ∀ᵐ y, (e.family hγ D v l a).toFun (permute π y) = ε * (e.family hγ D v l a).toFun y := by
  set b := hγ.scaled D l a with hb
  have h1 : (e.family hγ D v l a).toFun =ᵐ[volume] e.average b v := hv.avg_ae b
  have h2 := (measurePreserving_permute π).quasiMeasurePreserving.ae h1
  have h3 := e.measurePreserving_join.quasiMeasurePreserving.ae h
  have h4 : ∀ᵐ y : Config q, ∀ᵐ X : Config m, v (e.join X (permute π y)) = ε * v (e.join X y) := by
    refine Measure.ae_ae_of_ae_prod (p := fun p : Config q × Config m =>
      v (e.join p.2 (permute π p.1)) = ε * v (e.join p.2 p.1))
      ((Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3).mono
      fun p hp => ?_)
    simpa only [Prod.fst_swap, Prod.snd_swap, e.leaving_join, e.staying_join] using hp
  filter_upwards [h1, h2, h4] with y h5 h6 h7
  rw [h5, h6, Division.average, Division.average, ← integral_const_mul]
  refine integral_congr_ae (h7.mono fun X hX => ?_)
  beta_reduce
  rw [hX, mul_smul_comm]

section Coefficients

variable (hWI : WeightedIdentity) (hS : StayingEstimate)
  (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 (tagExponent mol q D))
  {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)

include hWI hS h hΦ

/-- The coefficients are symmetric. -/
lemma vec_permute {i : ι} {π : Equiv.Perm (Fin q)} {ε : ℂ}
    (hu : ∀ᵐ x, u i (e.join (e.leaving x) (permute π (e.staying x))) = ε * u i x) {t : ℤ}
    (C : SeriesCoefficient (Φ i t)) (j : Fin C.size) :
    ∀ᵐ y, (C.vec j).toFun (permute π y) = ε * (C.vec j).toFun y := by
  have hav := (h.isConeFunction hWI hS i).isAveraged hγ mol
  refine permute_ae_iff.2 fun η hη => ?_
  set B₁ := pairWith _ (isTest_permute π⁻¹ hη).memLp with hB₁
  set B₀ := pairWith η hη.memLp with hB₀
  have h1 := ((hΦ.series i).map (B := B₁) (isScaleMap_pairWith _)).sub
    (((hΦ.series i).map (B := B₀) (isScaleMap_pairWith _)).const_smul ε)
  have h2 : ∀ l a, B₁ (Φ i t l a) - ε • B₀ (Φ i t l a) = 0 := fun l a => by
    refine congrFun (congrFun (h1.eq_zero_of_order (τ := t - 1) ((HasOrder.zero _).congr
      fun l _ a => ?_) (sub_one_lt t)) l) a
    exact sub_eq_zero.2 (permute_ae_iff.1 (family_permute hγ hav hu l a) η hη)
  have h3 := C.mem (LinearMap.ker (B₁ - ε • B₀)) (fun l a => by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply] using h2 l a) j
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero,
    smul_eq_mul] using h3

/-- The coefficients are first components of pairs in the graph, with the zeros of the functions. -/
lemma exists_mem_zeroGraph (i : ι) {t : ℤ} (C : SeriesCoefficient (Φ i t)) (j : Fin C.size) :
    ∃ f, (C.vec j, f) ∈
      zeroGraph mol q L {a | VanishesWhen (e (.inr a.1)) a.2 (u i)} := by
  have hm := h.leaving_pos
  have hu := h.isConeFunction hWI hS
  set P : Set (Fin q × R3) := {a | VanishesWhen (e (.inr a.1)) a.2 (u i)} with hP
  obtain ⟨-, h1⟩ := h.source hWI hS hγ i fun i' _ => ⟨hΦ.order i', (hΦ.series i').hasExpansionTo⟩
  have h2 := fun τ => ((hΦ.series i).hasExpansionTo (τ + 1)).comp_testOp
    (OpenTest.isTestOp_divergence hγ.cone) |>.exp_pow_smul (-1) 0 D
  have h3 := fun τ => (hu i).rest_expansion (mol := mol) hγ h.cone hm h1 (hΦ.order i) (τ + 2)
    ((hΦ.series i).hasExpansionTo _)
  obtain ⟨Ψ, hΨ⟩ := HasSeries.exists_of_expansions fun τ =>
    ((h2 τ).mono (by omega)).add ((h3 τ).mono (by omega))
  have h4 : ∀ l a, _ ∈ zeroGraph mol q L P := fun l a =>
    (⟨(hu i).family_equation h.cone hm h.rate_pos.ne' (h.equation i)
      (h.avg_source hWI hS hγ i).1 l a, fun a' ha' => ?_⟩ : _ ∧ _)
  · have h5 : ∀ l a, (Φ i t l a, Ψ t l a) ∈ zeroGraph mol q L P := by
      refine fun l a => (hΦ.series i).mem_zeroGraph (hΨ.congr fun l _ a => ?_) h4 t l a
      have h6 : ((D * Real.exp (-l) : ℝ) : ℂ) =
          (D : ℂ) * ((Real.exp (((-1 : ℤ) : ℝ) * l) * l ^ 0 : ℝ) : ℂ) := by
        push_cast
        ring_nf
      rw [h6]
    obtain ⟨p, hp, hp'⟩ := C.mem ((zeroGraph mol q L P).map (LinearMap.fst ℂ _ _))
      (fun l a => ⟨_, h5 l a, rfl⟩) j
    exact ⟨p.2, by rwa [← hp']⟩
  · obtain ⟨g, hg⟩ := (hu i).memH1
    exact (e.vanishesWhen_average (hγ.scaled D l a).2.1 hg.memLp ha').congr_ae
      (((hu i).isAveraged hγ mol).avg_ae _)

/-- **The coefficients are regular.** -/
theorem isRegular_toLog (i : ι) {t : ℤ} (C : SeriesCoefficient (Φ i t)) :
    C.toLog.IsRegular 𝒞 := by
  have h0 : ContDiffOn ℝ ∞ (fun X : Config m => ‖X‖⁻¹ • X) 𝒞 :=
    (hγ.cone.contDiffOn_norm.inv fun X hX => norm_ne_zero_iff.2 (hγ.cone.ne_zero X hX)).smul
      contDiffOn_id
  refine ⟨fun j p => (C.smooth j p).comp h0 fun X hX => hγ.cone.smul_mem _
    (inv_pos.2 (norm_pos_iff.2 (hγ.cone.ne_zero X hX))) X hX, fun j p s hs X hX => ?_, ?_⟩
  · have h1 : ‖s • X‖⁻¹ • s • X = ‖X‖⁻¹ • X := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ hs.ne', one_mul]
    exact congrArg (C.coeff j p) h1
  · choose f hf using h.exists_mem_zeroGraph hWI hS hγ hΦ i C
    choose w hw hw' using fun j => isWeightedH2_of_mem_shiftedGraph (hf j).1
    have h1 : ∀ᶠ w' in 𝓝[>] (0 : ℝ), ∀ j, w' ≤ w j := eventually_all.2 fun j =>
      (eventually_le_nhds (hw j)).filter_mono nhdsWithin_le_nhds
    obtain ⟨w', h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨w', h3, fun j => hw' j w' (h2 j)⟩

/-- The coefficients have the zeros of the functions. -/
lemma vanishesWhen_vec {i : ι} {j : Fin q} {p : R3} (hu : VanishesWhen (e (.inr j)) p (u i))
    {t : ℤ} (C : SeriesCoefficient (Φ i t)) (k : Fin C.size) :
    VanishesWhen j p (C.vec k).toFun := by
  obtain ⟨f, hf⟩ := h.exists_mem_zeroGraph hWI hS hγ hΦ i C k
  exact hf.2 (j, p) hu

/-- **The first coefficient.** -/
lemma leading_toLog (C : ∀ i t, SeriesCoefficient (Φ i t)) (i : ι)
    (hi : ∀ i', grade i' < grade i → ∀ s : ℕ, (C i' (grade i' - s)).toLog.IsZeroOn 𝒞) :
    (∀ s < grade i, (C i (grade i - s)).toLog.IsZeroOn 𝒞) ∧
      ∀ X ∈ 𝒞, IsLocalizedSolution mol L ((C i (grade i - grade i)).toLog.value 0 X) ∧
        ∀ l, (C i (grade i - grade i)).toLog.value l X =
          (C i (grade i - grade i)).toLog.value 0 X := by
  obtain ⟨h1, h2, -⟩ := (h.solvesFormally hWI hS hγ hΦ C).leading h.rate_pos h.leaving_pos
    (fun i s => h.isRegular_toLog hWI hS hγ hΦ i (C i _)) h.cone subset_rfl i
      fun i' hi' => hi i' (h.grade_lt i i' hi')
  refine ⟨h1, fun X hX => ⟨(h2 X hX).1, fun l => funext fun y => ?_⟩⟩
  have h3 := (C i (grade i - grade i)).toLog_value_eq ((h2 X hX).2 l)
  simp only [SeriesCoefficient.toLog_value, h3]

end Coefficients

end IsConeSystem

end MolecularGround
