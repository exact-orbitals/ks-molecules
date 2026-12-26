module

public import MolecularGround.Analysis.OneElectronSpectral
public import MolecularGround.Analysis.WeightedSpace

/-!
# Regular solutions and the reduced inverse in spaces with a weight

At one low energy the reduced inverse is the full inverse. It shows that every solution in a space
with a weight is in `H²` and continuous (`exists_regular`). At a negative energy `L` the projection
to the level and the reduced inverse are bounded operators in these spaces
(`exists_isReducedInverse`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

variable {t : ℝ} {u v g : R3 → ℂ} {mol : Molecule}

/-! ### Regular solutions -/

/-- The equation at the energy `-c` in terms of the inverse of `h + c`. -/
theorem IsShiftedInverse.eq_of_isWeakSolution {c : ℝ} {B : 𝓗 →L[ℂ] 𝓗}
    (hB : IsShiftedInverse mol c B) {L : ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (h : IsWeakSolution mol L u g) :
    B (hg.toLp g + (L + c) • hu.toLp u) = hu.toLp u := by
  have h1 : MemLp (fun y => g y + (L + c) • u y) 2 volume := hg.add (hu.const_smul (L + c))
  have h2 : IsWeakSolution mol (-c : ℝ) u fun y => g y + (L + c) • u y := fun η hη => by
    rw [h η hη]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    push_cast
    module
  rw [isWeakSolution_iff hu h1] at h2
  have h3 : hg.toLp g + (L + c) • hu.toLp u =ᵐ[volume] fun y => g y + (L + c) • u y := by
    filter_upwards [Lp.coeFn_add (hg.toLp g) ((L + c) • hu.toLp u),
      Lp.coeFn_smul (L + c) (hu.toLp u), hg.coeFn_toLp, hu.coeFn_toLp] with y h4 h5 h6 h7
    rw [h4, Pi.add_apply, h5, Pi.smul_apply, h6, h7]
  refine (hB.eq_iff _ _).2 fun η hη => ?_
  have h4 := h2 η hη
  simp only [neg_mul, sub_neg_eq_add] at h4
  calc _ = ∫ y, (mol.oneElectron η y + c * η y) • u y :=
        integral_congr_ae (hu.coeFn_toLp.mono fun y hy => by simp only [hy])
    _ = ∫ y, η y • (g y + (L + c) • u y) := h4
    _ = _ := integral_congr_ae (h3.mono fun y hy => by simp only [hy])

theorem IsShiftedInverse.eq_of_solves {c : ℝ} {B : 𝓗 →L[ℂ] 𝓗} (hB : IsShiftedInverse mol c B)
    (ht : 0 ≤ t) {U U' G : 𝓗} (h : Solves (operatorPairing mol t) (testPairing t) (-c : ℝ) U G)
    (h' : Solves (operatorPairing mol t) (testPairing t) (-c : ℝ) U' G) : U = U' := by
  have hm : ∀ U : 𝓗, MemLp (ofWeighted t U) 2 volume := fun U => (hasWeight_ofWeighted U).memLp ht
  have h1 := hB.eq_of_isWeakSolution (hm U) (hm G) ((solves_iff ht).1 h)
  have h2 := hB.eq_of_isWeakSolution (hm U') (hm G) ((solves_iff ht).1 h')
  simp only [Complex.ofReal_neg, neg_add_cancel, zero_smul, add_zero] at h1 h2
  rw [← toWeighted_ofWeighted (t := t) U, ← toWeighted_ofWeighted (t := t) U']
  exact toWeighted_congr ((MemLp.toLp_eq_toLp_iff _ _).1 (h1.symm.trans h2))

/-- **Regular solutions.** Every solution in a space with a weight is in `H²` and continuous, and
its value at the origin is a bounded functional of the solution and of the right side. -/
theorem exists_regular (hR : ReducedInverse) (mol : Molecule) (ht : 0 ≤ t) :
    ∃ (c : ℝ) (e : 𝓗 →L[ℂ] ℂ), ∀ (L : ℂ) (U G : 𝓗),
      Solves (operatorPairing mol t) (testPairing t) L U G →
        ∃ v, Continuous v ∧ IsWeightedH2 t v ∧ toWeighted t v = U ∧
          v 0 = e (G + (L + c) • U) := by
  obtain ⟨c₀, hc₀, hB⟩ := exists_isShiftedInverse mol
  set c := max c₀ (t ^ 2) with hc
  have hc0 : 0 < c := hc₀.trans_le (le_max_left _ _)
  obtain ⟨B, hB⟩ := hB c (le_max_left _ _)
  have htc : t < √(-2 * -c) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have := le_max_right c₀ (t ^ 2)
    linarith
  obtain ⟨C, hC⟩ := hR mol (-c) t (by linarith) ht htc
  -- there is no bound state at this energy
  have h0 : ∀ u, ¬ IsBoundState mol (-c) u := fun u hu => by
    have h1 : IsWeakSolution mol (-c : ℝ) u fun _ => 0 :=
      (isWeakSolution_iff hu.memLp MemLp.zero').2 fun η hη => by simpa using hu.equation η hη
    have h2 := hB.eq_of_isWeakSolution hu.memLp MemLp.zero' h1
    have h3 : MemLp.toLp (fun _ : R3 => (0 : ℂ)) MemLp.zero' = (0 : 𝓗) := MemLp.toLp_zero _
    rw [h3, Complex.ofReal_neg, neg_add_cancel, zero_smul, add_zero, map_zero, ← h3] at h2
    exact hu.ne_zero ((hu.continuous.ae_eq_iff_eq volume continuous_zero).1
      ((MemLp.toLp_eq_toLp_iff _ _).1 h2.symm))
  have h1 : ∀ G : 𝓗, ∃ v, Continuous v ∧ IsWeightedH2 t v ∧
      Solves (operatorPairing mol t) (testPairing t) (-c : ℝ) (toWeighted t v) G ∧
      ‖v 0‖ ≤ C * ‖G‖ := fun G => by
    obtain ⟨v, hv, hv2, hveq, -, -, hv0⟩ := hC (ofWeighted t G) (hasWeight_ofWeighted G)
      fun u hu => absurd hu (h0 u)
    refine ⟨v, hv, hv2, ?_, ?_⟩
    · rw [← toWeighted_ofWeighted (t := t) G,
        solves_toWeighted_iff ht hv2.1 (hasWeight_ofWeighted G),
        isWeakSolution_iff (HasWeight.memLp hv2.1 ht) ((hasWeight_ofWeighted G).memLp ht)]
      exact hveq
    · have h2 := hv0 0
      simp only [exp_smul_ofWeighted, norm_zero, mul_zero, Real.exp_zero, one_mul] at h2
      rwa [← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  choose v hv hv2 hveq hv0 using h1
  have huniq : ∀ (w : R3 → ℂ) (G : 𝓗), Continuous w → HasWeight t w →
      Solves (operatorPairing mol t) (testPairing t) (-c : ℝ) (toWeighted t w) G → v G = w :=
    fun w G hw hw2 h => ((hv G).ae_eq_iff_eq volume hw).1
      (ae_eq_of_toWeighted_eq (hv2 G).1 hw2 (hB.eq_of_solves ht (hveq G) h))
  let e : 𝓗 →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun G => v G 0
      map_add' := fun G G' => by
        rw [huniq (fun y => v G y + v G' y) (G + G') ((hv G).add (hv G'))
          (HasWeight.add (hv2 G).1 (hv2 G').1) ?_]
        rw [toWeighted_add (hv2 G).1 (hv2 G').1]
        exact (hveq G).add (hveq G')
      map_smul' := fun a G => by
        rw [huniq (fun y => a • v G y) (a • G) ((hv G).const_smul a)
          (HasWeight.const_smul (hv2 G).1 a) ?_]
        · rfl
        rw [toWeighted_const_smul (hv2 G).1]
        exact (hveq G).smul a } C hv0
  refine ⟨c, e, fun L U G h => ⟨v (G + (L + c) • U), hv _, hv2 _, ?_, rfl⟩⟩
  exact hB.eq_of_solves ht (hveq _) (h.shift (by push_cast; module))

/-! ### The projection to a level -/

theorem hasWeight_zero_iff : HasWeight 0 u ↔ MemLp u 2 volume := by simp [HasWeight]

theorem isInLevel_iff {L : ℝ} : IsInLevel mol L u ↔ Continuous u ∧ HasWeight 0 u ∧
    Solves (operatorPairing mol 0) (testPairing 0) L (toWeighted 0 u) 0 := by
  have h1 : HasWeight 0 u → (Solves (operatorPairing mol 0) (testPairing 0) L (toWeighted 0 u) 0 ↔
      ∀ η : R3 → ℝ, IsTest η → ∫ y, (mol.oneElectron η y - L * η y) • u y = 0) := fun h => by
    rw [← toWeighted_zero (t := 0), solves_toWeighted_iff le_rfl h hasWeight_zero,
      isWeakSolution_iff (hasWeight_zero_iff.1 h) MemLp.zero']
    simp
  constructor
  · rintro (rfl | h)
    · have h2 : HasWeight 0 (0 : R3 → ℂ) := hasWeight_zero
      exact ⟨continuous_zero, h2, (h1 h2).2 fun η _ => by simp⟩
    · have h2 := hasWeight_zero_iff.2 h.memLp
      exact ⟨h.continuous, h2, (h1 h2).2 h.equation⟩
  · rintro ⟨hc, hw, hs⟩
    by_cases h0 : u = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, hc, hasWeight_zero_iff.1 hw, (h1 hw).1 hs⟩

theorem inner_toWeighted (hu : HasWeight (-t) u) (hv : HasWeight t v) :
    inner ℂ (toWeighted (-t) u) (toWeighted t v) = ∫ y, inner ℂ (u y) (v y) := by
  rw [inner_eq_integral_of_ae (coeFn_toWeighted hu) (coeFn_toWeighted hv)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem _root_.LinearMap.exists_orthonormal {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : V →ₗ[ℂ] H)
    (hJ : Function.Injective J) : ∃ (n : ℕ) (a : Fin n → V), Orthonormal ℂ (fun i => J (a i)) ∧
      ∀ u, u = ∑ i, (inner ℂ (J (a i)) (J u) : ℂ) • a i := by
  let b := stdOrthonormalBasis ℂ (LinearMap.range J)
  choose a ha using fun i => (b i).2
  refine ⟨_, a, ?_, fun u => hJ ?_⟩
  · simp only [ha]
    exact b.orthonormal.comp_linearIsometry (LinearMap.range J).subtypeₗᵢ
  · have h := congrArg Subtype.val (b.sum_repr' ⟨J u, LinearMap.mem_range_self _ _⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
    simp only [map_sum, map_smul, ha]
    exact h.symm

/-- An orthonormal basis of the functions at a negative level. -/
theorem exists_level_basis (hO : OneElectronLevels) (mol : Molecule) {L : ℝ} (hL : L < 0) :
    ∃ (n : ℕ) (a : Fin n → R3 → ℂ), (∀ i, IsInLevel mol L (a i)) ∧
      (∀ i j, ∫ y, inner ℂ (a i y) (a j y) = if i = j then 1 else 0) ∧
      ∀ u, IsInLevel mol L u → u = fun y => ∑ i, (∫ y, inner ℂ (a i y) (u y)) • a i y := by
  obtain ⟨N, f, hf⟩ := (hO mol).2.1 L hL
  have hfin : FiniteDimensional ℂ (levelFunctions mol L) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f)) ?_
    rintro u (rfl | hu)
    · exact Submodule.zero_mem _
    · obtain ⟨c, rfl⟩ := hf u hu
      have h1 : (fun y => ∑ j, c j * f j y) = ∑ j, c j • f j := by
        funext y
        simp
      rw [h1]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hl := fun u : levelFunctions mol L => isInLevel_iff.1 (mem_levelFunctions.1 u.2)
  let J : levelFunctions mol L →ₗ[ℂ] 𝓗 :=
    { toFun := fun u => toWeighted 0 u
      map_add' := fun u v => toWeighted_add (hl u).2.1 (hl v).2.1
      map_smul' := fun c u => toWeighted_const_smul (hl u).2.1 c }
  have hJ : ∀ u v, J u = J v → (u : R3 → ℂ) = v := fun u v h =>
    ((hl u).1.ae_eq_iff_eq volume (hl v).1).1 (ae_eq_of_toWeighted_eq (hl u).2.1 (hl v).2.1 h)
  have hin : ∀ u v : levelFunctions mol L, inner ℂ (J u) (J v) = ∫ y, inner ℂ (u.1 y) (v.1 y) :=
    fun u v => by
      have h := inner_toWeighted (t := 0) (u := u.1) (v := v.1)
        (by rw [neg_zero]; exact (hl u).2.1) (hl v).2.1
      rwa [neg_zero] at h
  obtain ⟨n, a, ha, h⟩ := J.exists_orthonormal fun u v h => Subtype.ext (hJ u v h)
  refine ⟨n, fun i => a i, fun i => (a i).2, fun i j => ?_, fun u hu => ?_⟩
  · rw [← hin]
    exact orthonormal_iff_ite.1 ha i j
  · obtain ⟨u, rfl⟩ : ∃ w : levelFunctions mol L, w.1 = u := ⟨⟨u, mem_levelFunctions.2 hu⟩, rfl⟩
    refine (congrArg Subtype.val (h u)).trans (funext fun y => ?_)
    simp only [hin]
    simp

theorem IsInLevel.hasWeight (hO : OneElectronLevels) {L : ℝ} (hL : L < 0) (ht : t < √(-2 * L))
    (hu : IsInLevel mol L u) : HasWeight t u := by
  rcases hu with rfl | hu
  · exact hasWeight_zero
  · exact (hO mol).2.2 L hL u hu t ht

/-- The projection to a level in the space with a weight. -/
theorem exists_levelProjection (hO : OneElectronLevels) (mol : Molecule) {L : ℝ} (hL : L < 0)
    (ht : 0 ≤ t) (ht' : t < √(-2 * L)) : ∃ P : 𝓗 →L[ℂ] 𝓗,
      (∀ U, ∃ v, IsInLevel mol L v ∧ toWeighted t v = P U) ∧
      (∀ u U, IsInLevel mol L u →
        inner ℂ (toWeighted (-t) u) (P U) = inner ℂ (toWeighted (-t) u) U) ∧
      ∀ U, (∀ u, IsInLevel mol L u → inner ℂ (toWeighted (-t) u) U = 0) → P U = 0 := by
  obtain ⟨n, a, ha, hab, hspan⟩ := exists_level_basis hO mol hL
  have hw : ∀ i, HasWeight t (a i) := fun i => (ha i).hasWeight hO hL ht'
  have hw' : ∀ i, HasWeight (-t) (a i) := fun i => (hw i).mono (by linarith)
  let P : 𝓗 →L[ℂ] 𝓗 :=
    ∑ i, (innerSL ℂ (toWeighted (-t) (a i))).smulRight (toWeighted t (a i))
  have hP : ∀ U, P U = ∑ i, (inner ℂ (toWeighted (-t) (a i)) U : ℂ) • toWeighted t (a i) :=
    fun U => by simp [P]
  refine ⟨P, fun U => ?_, fun u U hu => ?_, fun U hU => ?_⟩
  · refine ⟨fun y => ∑ i, (inner ℂ (toWeighted (-t) (a i)) U : ℂ) • a i y, ?_, ?_⟩
    · have h : ∑ i, (inner ℂ (toWeighted (-t) (a i)) U : ℂ) • a i ∈ levelFunctions mol L :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_levelFunctions.2 (ha i))
      convert mem_levelFunctions.1 h using 1
      funext y
      simp
    · rw [(HasWeight.sum _ fun i _ => (hw i).const_smul _).2, hP]
      exact Finset.sum_congr rfl fun i _ => toWeighted_const_smul (hw i) _
  · rw [hspan u hu, (HasWeight.sum _ fun i _ => (hw' i).const_smul _).2, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : inner ℂ (toWeighted (-t) (a j)) (P U) = inner ℂ (toWeighted (-t) (a j)) U := by
      simp_rw [hP, inner_sum, inner_smul_right, inner_toWeighted (hw' j) (hw _), hab]
      simp
    rw [toWeighted_const_smul (hw' j), inner_smul_left, inner_smul_left, h]
  · rw [hP]
    exact Finset.sum_eq_zero fun i _ => by rw [hU _ (ha i), zero_smul]

/-- A linear relation with bounded solutions, of which there is only one, is a bounded operator. -/
theorem _root_.Submodule.exists_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (S : Submodule ℂ (E × F)) (C : ℝ)
    (h : ∀ x, ∃ y, (x, y) ∈ S ∧ ‖y‖ ≤ C * ‖x‖) (h0 : ∀ y, (0, y) ∈ S → y = 0) :
    ∃ T : E →L[ℂ] F, ∀ x y, (x, y) ∈ S ↔ T x = y := by
  choose T hT hC using h
  have h1 : ∀ x y, (x, y) ∈ S → T x = y := fun x y hy => by
    have h2 := S.sub_mem (hT x) hy
    rw [Prod.mk_sub_mk, sub_self] at h2
    exact sub_eq_zero.1 (h0 _ h2)
  refine ⟨LinearMap.mkContinuous
    { toFun := T
      map_add' := fun x y => h1 _ _ (S.add_mem (hT x) (hT y))
      map_smul' := fun c x => h1 _ _ (S.smul_mem c (hT x)) } C hC, fun x y => ⟨h1 x y, ?_⟩⟩
  rintro rfl
  exact hT x

/-- **The reduced inverse as an operator.** In the space with the weight `e^{t|y|}` there are the
projection `P` to the level and the inverse `R` of `h - L` off the level. -/
theorem exists_isReducedInverse (hO : OneElectronLevels) (hR : ReducedInverse) (mol : Molecule)
    {L : ℝ} (hL : L < 0) (ht : 0 ≤ t) (ht' : t < √(-2 * L)) : ∃ P R : 𝓗 →L[ℂ] 𝓗,
      IsReducedInverse (operatorPairing mol t) (testPairing t) (L : ℂ) P R ∧
      ∀ f, HasWeight t f → ∃ v, IsLevelPart mol L f v ∧ toWeighted t v = P (toWeighted t f) := by
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_levelProjection hO mol hL ht ht'
  obtain ⟨c₀, -, hc⟩ := exists_isShiftedInverse mol
  obtain ⟨B, hB⟩ := hc c₀ le_rfl
  obtain ⟨C, hC⟩ := hR mol L t hL ht ht'
  have hw : ∀ {u}, IsInLevel mol L u → HasWeight t u := fun hu => hu.hasWeight hO hL ht'
  have hw' : ∀ {u}, IsInLevel mol L u → HasWeight (-t) u := fun hu => (hw hu).mono (by linarith)
  have hPP : ∀ U, P (U - P U) = 0 := fun U => hP3 _ fun u hu => by
    rw [inner_sub_right, hP2 u U hu, sub_self]
  have hsolves : ∀ {u}, IsInLevel mol L u →
      Solves (operatorPairing mol t) (testPairing t) L (toWeighted t u) 0 := fun {u} hu => by
    have h := (solves_toWeighted_iff le_rfl (isInLevel_iff.1 hu).2.1 hasWeight_zero).1
      (by rw [toWeighted_zero]; exact (isInLevel_iff.1 hu).2.2)
    rw [← toWeighted_zero (t := t)]
    exact (solves_toWeighted_iff ht (hw hu) hasWeight_zero).2 h
  -- a solution of the homogeneous equation is in the level
  have hker : ∀ V, Solves (operatorPairing mol t) (testPairing t) L V 0 → P V = 0 → V = 0 :=
    fun V hV hPV => by
      obtain ⟨c, e, he⟩ := exists_regular hR mol ht
      obtain ⟨v, hv, hv2, rfl, -⟩ := he L V 0 hV
      have hv0 : HasWeight 0 v := HasWeight.mono hv2.1 ht
      have hin : IsInLevel mol L v := by
        refine isInLevel_iff.2 ⟨hv, hv0, ?_⟩
        rw [← toWeighted_zero (t := 0), solves_toWeighted_iff le_rfl hv0 hasWeight_zero]
        rwa [← toWeighted_zero (t := t), solves_toWeighted_iff ht hv2.1 hasWeight_zero] at hV
      have h := hP2 v (toWeighted t v) hin
      rw [hPV, inner_zero_right, inner_toWeighted (hw' hin) hv2.1] at h
      have h2 := inner_toWeighted (t := 0) (by rwa [neg_zero]) hv0
      rw [← h, neg_zero, inner_self_eq_zero] at h2
      rw [toWeighted_congr (ae_eq_of_toWeighted_eq hv0 hasWeight_zero
        (h2.trans toWeighted_zero.symm)), toWeighted_zero]
  let S : Submodule ℂ (𝓗 × 𝓗) :=
    { carrier := {x | Solves (operatorPairing mol t) (testPairing t) L x.2 (x.1 - P x.1) ∧
        P x.2 = 0}
      zero_mem' := ⟨fun i => by simp, by simp⟩
      add_mem' := fun {x y} hx hy => ⟨by
        have h := hx.1.add hy.1
        rwa [sub_add_sub_comm, ← map_add] at h, by
        simp only [Prod.snd_add, map_add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun c x hx => ⟨by
        have h := hx.1.smul c
        rwa [smul_sub, ← map_smul] at h, by
        simp only [Prod.smul_snd, map_smul, hx.2, smul_zero]⟩ }
  have hS : ∀ x y, (x, y) ∈ S ↔ Solves (operatorPairing mol t) (testPairing t) L y (x - P x) ∧
      P y = 0 := fun _ _ => Iff.rfl
  obtain ⟨R, hR⟩ := S.exists_continuousLinearMap (C * (1 + ‖P‖)) (fun G => by
    have hin : ∀ {u}, IsInLevel mol L u → ∀ V : 𝓗, ∫ y, inner ℂ (u y) (ofWeighted t V y) =
        inner ℂ (toWeighted (-t) u) V := fun hu V => by
      rw [← inner_toWeighted (hw' hu) (hasWeight_ofWeighted V), toWeighted_ofWeighted]
    obtain ⟨v, -, hv2, hveq, hvo, hvC, -⟩ := hC (ofWeighted t (G - P G))
      (hasWeight_ofWeighted _) fun u hu => by
        rw [hin (Or.inr hu), inner_sub_right, hP2 u G (Or.inr hu), sub_self]
    refine ⟨toWeighted t v, (hS _ _).2 ⟨?_, hP3 _ fun u hu => ?_⟩, ?_⟩
    · rw [← toWeighted_ofWeighted (t := t) (G - P G),
        solves_toWeighted_iff ht hv2.1 (hasWeight_ofWeighted _),
        isWeakSolution_iff (HasWeight.memLp hv2.1 ht) ((hasWeight_ofWeighted _).memLp ht)]
      exact hveq
    · rcases hu with rfl | hu
      · have h : toWeighted (-t) (0 : R3 → ℂ) = 0 := toWeighted_zero
        rw [h, inner_zero_left]
      · rw [inner_toWeighted (hw' (Or.inr hu)) hv2.1, hvo u hu]
    · have h1 : ‖toWeighted t v‖ ≤ C * ‖G - P G‖ := by
        simp only [exp_smul_ofWeighted] at hvC
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
          ofReal_norm, ofReal_norm, Lp.eNorm_def, Lp.eNorm_def, ENNReal.ofReal_coe_nnreal,
          eLpNorm_congr_ae (coeFn_toWeighted hv2.1)]
        exact hvC
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) C.coe_nonneg
      rw [add_mul, one_mul]
      exact add_le_add_right (P.le_opNorm G) _) fun V hV => by
        rw [hS, map_zero, sub_zero] at hV
        exact hker V hV.1 hV.2
  have hPin : ∀ U, Solves (operatorPairing mol t) (testPairing t) L (P U) 0 := fun U => by
    obtain ⟨v, hv, hvU⟩ := hP1 U
    exact hvU ▸ hsolves hv
  have hzero : ∀ U G, Solves (operatorPairing mol t) (testPairing t) L U G → P G = 0 := by
    intro U G h
    refine hP3 _ fun u hu => ?_
    have hu1 := hasWeight_zero_iff.1 (isInLevel_iff.1 hu).2.1
    have hU1 := (hasWeight_ofWeighted (t := t) U).memLp ht
    have hG1 := (hasWeight_ofWeighted (t := t) G).memLp ht
    have h1 := hB.eq_of_isWeakSolution hU1 hG1 ((solves_iff ht).1 h)
    have h2 := hB.eq_of_isWeakSolution hu1 MemLp.zero'
      ((solves_toWeighted_iff ht (hw hu) hasWeight_zero).1 (by
        rw [toWeighted_zero]; exact hsolves hu))
    have h3 := hB.isPositive.isSymmetric (MemLp.toLp _ MemLp.zero' + ((L : ℂ) + c₀) • hu1.toLp u)
      (hG1.toLp _ + ((L : ℂ) + c₀) • hU1.toLp _)
    have h4 : MemLp.toLp (fun _ : R3 => (0 : ℂ)) MemLp.zero' = (0 : 𝓗) := MemLp.toLp_zero _
    rw [ContinuousLinearMap.coe_coe, h1, h2, h4, zero_add, inner_add_right, inner_smul_left,
      inner_smul_right, ← Complex.ofReal_add, Complex.conj_ofReal, add_eq_right, L2.inner_def] at h3
    rw [← toWeighted_ofWeighted (t := t) G, inner_toWeighted (hw' hu) (hasWeight_ofWeighted G),
      ← h3]
    refine integral_congr_ae ?_
    filter_upwards [hu1.coeFn_toLp, hG1.coeFn_toLp] with y h5 h6
    rw [h5, h6]
  refine ⟨P, R, ⟨hzero, fun U G h => ?_, fun U => ?_⟩, fun f hf => ?_⟩
  · have h1 : R G = U - P U := (hR _ _).1 ((hS _ _).2 ⟨?_, hPP U⟩)
    · rw [h1, add_sub_cancel]
    · rw [hzero U G h, sub_zero]
      have h2 := h.add ((hPin U).smul (-1))
      simpa [← sub_eq_add_neg] using h2
  · refine (hR _ _).1 ((hS _ _).2 ⟨?_, map_zero P⟩)
    rw [← map_sub, hPP]
    exact fun i => by simp
  · obtain ⟨v, hv, hvf⟩ := hP1 (toWeighted t f)
    refine ⟨v, ⟨hv, fun u hu => ?_⟩, hvf⟩
    have h := hP2 u (toWeighted t f) (Or.inr hu)
    rw [← hvf] at h
    have h1 := toWeighted_add hf ((hw hv).const_smul (-1))
    have h2 : HasWeight t fun y => f y + (-1 : ℂ) • v y := hf.add ((hw hv).const_smul (-1))
    simp only [sub_eq_add_neg, ← neg_one_smul ℂ (v _)]
    rw [← inner_toWeighted (hw' (Or.inr hu)) h2, h1, toWeighted_const_smul (hw hv), inner_add_right,
      ← h, inner_smul_right]
    ring

end MolecularGround
