module

public import MolecularGround.Analysis.SystemEquation
public import MolecularGround.Analysis.TagExponent

/-!
# The formal solution of a system

The coefficients of the series of the averages, as functions of the direction of `X`
(`SeriesCoefficient.toLog`), give a formal solution of the system
(`IsConeSystem.solvesFormally`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)} {γ : Config m → ℝ}

/-! ## Integrals with their values -/

/-- `f` is integrable and has the integral `c`. -/
def IntegralIs (f : Config q → ℂ) (c : ℂ) : Prop := Integrable f ∧ ∫ y, f y = c

namespace IntegralIs

variable {f g : Config q → ℂ} {c d : ℂ}

lemma congr (h : IntegralIs f c) (hf : ∀ y, g y = f y) (hc : d = c) : IntegralIs g d := by
  rw [show g = f from funext hf, hc]
  exact h

lemma add (h : IntegralIs f c) (h' : IntegralIs g d) : IntegralIs (fun y => f y + g y) (c + d) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

lemma sub (h : IntegralIs f c) (h' : IntegralIs g d) : IntegralIs (fun y => f y - g y) (c - d) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩

lemma const_mul (h : IntegralIs f c) (a : ℂ) : IntegralIs (fun y => a * f y) (a * c) :=
  ⟨h.1.const_mul a, by rw [integral_const_mul, h.2]⟩

lemma sum {κ : Type*} {s : Finset κ} {f : κ → Config q → ℂ} {c : κ → ℂ}
    (h : ∀ j ∈ s, IntegralIs (f j) (c j)) : IntegralIs (fun y => ∑ j ∈ s, f j y) (∑ j ∈ s, c j) :=
  ⟨integrable_finsetSum _ fun j hj => (h j hj).1, by
    rw [integral_finsetSum _ fun j hj => (h j hj).1]
    exact Finset.sum_congr rfl fun j hj => (h j hj).2⟩

end IntegralIs

namespace SeriesCoefficient

variable {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ)

/-- The coefficient as a function of the direction of `X`. -/
def toLog : LogCoefficient m q where
  size := C.size
  logDegree := C.degree
  space j := (C.vec j).toFun
  coeff j p X := C.coeff j p (‖X‖⁻¹ • X)

lemma toLog_value (l : ℝ) (X : Config m) (y : Config q) :
    C.toLog.value l X y = ∑ j, C.factor j l (‖X‖⁻¹ • X) * (C.vec j).toFun y := by
  simp only [LogCoefficient.value, factor, Finset.sum_mul]
  rfl

/-- The factors with the weight of the series. -/
def weightedFactor (γ : Config m → ℝ) (l : ℝ) (X : Config m) (j : Fin C.size) : ℂ :=
  seriesWeight γ l X • C.factor j l X

lemma contDiffOn_weightedFactor (hγ : IsConeExponent 𝒞 γ) (l : ℝ) :
    ContDiffOn ℝ ∞ (C.weightedFactor γ l) 𝒞 :=
  contDiffOn_pi.2 fun j => (hγ.contDiffOn_seriesWeight l).smul (C.contDiffOn_factor j l)

/-- The linear map `v ↦ ∑ⱼ vⱼ cⱼ`. -/
def pair {N : ℕ} (c : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℂ :=
  ∑ j, ((ContinuousLinearMap.mul ℝ ℂ).flip (c j)).comp (ContinuousLinearMap.proj j)

lemma pair_apply {N : ℕ} (c v : Fin N → ℂ) : pair c v = ∑ j, v j * c j := by
  simp [pair, sum_apply, mul_comm]

/-- The term of the series with the coefficient `C`. -/
def term (γ : Config m → ℝ) (l : ℝ) (y : Config q) (X : Config m) : ℂ :=
  pair (fun j => (C.vec j).toFun y) (C.weightedFactor γ l X)

lemma component_eq_pair (γ : Config m → ℝ) (l : ℝ) (φ : Config q → ℝ) :
    IsConeSystem.component C γ l φ =
      fun X => pair (fun j => ∫ y, φ y • (C.vec j).toFun y) (C.weightedFactor γ l X) := by
  funext X
  simp only [IsConeSystem.component, pair_apply, weightedFactor, Finset.smul_sum, smul_mul_assoc]

lemma integralIs_pair {φ : Config q → ℝ} (hφ : MemLp φ 2 volume) (v : Fin C.size → ℂ) :
    IntegralIs (fun y => φ y • pair (fun j => (C.vec j).toFun y) v)
      (pair (fun j => ∫ y, φ y • (C.vec j).toFun y) v) := by
  have h1 := IntegralIs.sum (s := Finset.univ) fun j _ => IntegralIs.const_mul
    (⟨L2Limit.integrable_smul hφ (C.vec j).memLp, rfl⟩ :
      IntegralIs (fun y => φ y • (C.vec j).toFun y) _) (v j)
  refine h1.congr (fun y => ?_) (pair_apply _ _)
  simp only [pair_apply, Finset.smul_sum, mul_smul_comm]

/-- The integral of a term against a function of `y`. -/
lemma integralIs_term {φ : Config q → ℝ} (hφ : MemLp φ 2 volume) (γ : Config m → ℝ) (l : ℝ)
    (X : Config m) :
    IntegralIs (fun y => φ y • C.term γ l y X) (IsConeSystem.component C γ l φ X) :=
  (C.integralIs_pair hφ (C.weightedFactor γ l X)).congr (fun _ => rfl)
    (congrFun (C.component_eq_pair γ l φ) X)

/-- The integral with a factor that depends on `X` and `y`. -/
lemma integralIs_mul_term {φ : Config q → ℝ} {s : Config m → Config q → ℂ} {X : Config m}
    (hs : ∀ j, Integrable fun y => φ y • (s X y * (C.vec j).toFun y)) (γ : Config m → ℝ) (l : ℝ) :
    IntegralIs (fun y => φ y • (s X y * C.term γ l y X))
      (IsConeSystem.componentMul C γ l φ s X) := by
  have h1 := IntegralIs.sum (s := Finset.univ) fun j _ => IntegralIs.const_mul
    (⟨hs j, rfl⟩ : IntegralIs (fun y => φ y • (s X y * (C.vec j).toFun y)) _)
    (C.weightedFactor γ l X j)
  refine h1.congr (fun y => ?_) ?_
  · simp only [term, pair_apply, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, mul_smul_comm]
  · simp only [IsConeSystem.componentMul, weightedFactor, Finset.smul_sum, smul_mul_assoc]

/-- The radial derivative of a term. -/
lemma integralIs_fderiv_term (hγ : IsConeExponent 𝒞 γ) {φ : Config q → ℝ} (hφ : MemLp φ 2 volume)
    (l : ℝ) {X : Config m} (hX : X ∈ 𝒞) :
    IntegralIs (fun y => φ y • fderiv ℝ (C.term γ l y) X X)
      (fderiv ℝ (IsConeSystem.component C γ l φ) X X) := by
  have h1 : DifferentiableAt ℝ (C.weightedFactor γ l) X :=
    ((C.contDiffOn_weightedFactor hγ l).contDiffAt (hγ.cone.isOpen.mem_nhds hX)).differentiableAt
      (by simp)
  have h2 : ∀ c, fderiv ℝ (fun X => pair c (C.weightedFactor γ l X)) X X =
      pair c (fderiv ℝ (C.weightedFactor γ l) X X) := fun c => by
    have h3 : HasFDerivAt (fun X => pair c (C.weightedFactor γ l X)) _ X :=
      (pair c).hasFDerivAt.comp X h1.hasFDerivAt
    rw [h3.fderiv]
    rfl
  refine (C.integralIs_pair hφ (fderiv ℝ (C.weightedFactor γ l) X X)).congr
    (fun y => congrArg (φ y • ·) (h2 _)) ?_
  rw [component_eq_pair]
  exact h2 _

/-- The Laplacian of a term. -/
lemma integralIs_laplacian_term (hγ : IsConeExponent 𝒞 γ) {φ : Config q → ℝ}
    (hφ : MemLp φ 2 volume) (l : ℝ) {X : Config m} (hX : X ∈ 𝒞) :
    IntegralIs (fun y => φ y • Δ (C.term γ l y) X)
      (Δ (IsConeSystem.component C γ l φ) X) := by
  have h1 : ContDiffAt ℝ 2 (C.weightedFactor γ l) X :=
    ((C.contDiffOn_weightedFactor hγ l).contDiffAt (hγ.cone.isOpen.mem_nhds hX)).of_le
      (by simp)
  have h2 : ∀ c, Δ (fun X => pair c (C.weightedFactor γ l X)) X =
      pair c (Δ (C.weightedFactor γ l) X) := fun c =>
    h1.laplacian_CLM_comp_left (l := pair c)
  refine (C.integralIs_pair hφ (Δ (C.weightedFactor γ l) X)).congr
    (fun y => congrArg (φ y • ·) (h2 _)) ?_
  rw [component_eq_pair]
  exact h2 _

lemma component_eq_zero (h : C.size = 0) (γ : Config m → ℝ) (l : ℝ) (φ : Config q → ℝ) :
    IsConeSystem.component C γ l φ = 0 := by
  have := Fin.isEmpty_iff.2 h
  funext X
  simp [IsConeSystem.component]

lemma componentMul_eq_zero (h : C.size = 0) (γ : Config m → ℝ) (l : ℝ) (φ : Config q → ℝ)
    (s : Config m → Config q → ℂ) (X : Config m) :
    IsConeSystem.componentMul C γ l φ s X = 0 := by
  have := Fin.isEmpty_iff.2 h
  simp [IsConeSystem.componentMul]

lemma term_eq_zero (h : C.size = 0) (γ : Config m → ℝ) (l : ℝ) (y : Config q) (X : Config m) :
    C.term γ l y X = 0 := by
  have := Fin.isEmpty_iff.2 h
  simp [term, pair_apply]

/-- A factor that does not depend on `y`. -/
lemma componentMul_const {s : Config m → Config q → ℂ} {X : Config m} {r : ℂ} (hs : ∀ y, s X y = r)
    (γ : Config m → ℝ) (l : ℝ) (φ : Config q → ℝ) :
    IsConeSystem.componentMul C γ l φ s X = r * IsConeSystem.component C γ l φ X := by
  have h1 : ∀ j, ∫ y, φ y • (r * (C.vec j).toFun y) = r * ∫ y, φ y • (C.vec j).toFun y :=
    fun j => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => (mul_smul_comm _ _ _).symm)
  simp only [IsConeSystem.componentMul, IsConeSystem.component, hs, h1, mul_smul_comm,
    Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]

/-- The terms are the terms of a series in the powers of `|X|`. -/
lemma seriesTerm_toLog (h𝒞 : IsOpenCone 𝒞) {t : ℤ}
    (hC : ∀ j l, ∀ X ∈ 𝒞, C.factor j l X =
      (‖X‖ ^ t : ℝ) • C.factor j (l + Real.log ‖X‖) (‖X‖⁻¹ • X))
    (γ : Config m → ℝ) (l : ℝ) (y : Config q) {X : Config m} (hX : X ∈ 𝒞) :
    seriesTerm γ t (fun l X => C.toLog.value l X y) l X = C.term γ l y X := by
  have hr : 0 < ‖X‖ := norm_pos_iff.2 (h𝒞.ne_zero X hX)
  have h1 : Real.exp (-(l * γ X)) * ‖X‖ ^ ((t : ℝ) - γ X) = seriesWeight γ l X * ‖X‖ ^ t := by
    rw [Real.rpow_sub hr, Real.rpow_intCast, seriesWeight, logPower, neg_add, Real.exp_add,
      Real.rpow_def_of_pos hr, mul_comm (Real.log ‖X‖), Real.exp_neg (γ X * _)]
    ring
  simp only [seriesTerm, toLog_value, term, pair_apply, weightedFactor, h1, Finset.smul_sum,
    fun j => hC j l X hX]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, smul_mul_assoc]

end SeriesCoefficient

/-- The averages at `l + s` are the averages at `l` for the dilated test functions. -/
lemma Division.family_add (e : Division n m q) (h : IsConeExponent 𝒞 γ) (D : ℝ) (v : Config n → ℂ)
    (l s : ℝ) (a : OpenTest 𝒞) :
    e.family h D v (l + s) a = e.family h D v l (OpenTest.dilate h.cone s a) := by
  refine congrArg (fun b => e.avg v (h.weighted D b)) (OpenTest.ext_of_mem fun x _ => ?_)
  simp only [OpenTest.dilate_apply, smul_smul, ← Real.exp_add, ← mul_assoc]
  ring_nf

namespace IsConeSystem

variable {e : Division n m q} {D L : ℝ} {mol : Molecule} {ι : Type} {grade : ι → ℕ}
  {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- The terms of the series in the powers of `|X|`. -/
lemma HasSystemSeries.seriesTerm_eq {γ : Config m → ℝ} {hγ : IsConeExponent 𝒞 γ}
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)
    (C : ∀ i t, SeriesCoefficient (Φ i t)) {i : ι} {s : ℕ} {t : ℤ} (hs : (grade i : ℤ) - s = t)
    (l : ℝ) (y : Config q) {X : Config m} (hX : X ∈ 𝒞) :
    seriesTerm γ (grade i - s) (fun l X => (C i (grade i - s)).toLog.value l X y) l X =
      (C i t).term γ l y X := by
  subst hs
  have h1 := (C i (grade i - s)).seriesTerm_toLog hγ.cone (fun j l X hX =>
    (hΦ.series i).density_homogeneous hγ.cone (e.family_add hγ D (u i)) (C i _).indep
      (C i _).contDiffOn_factor (C i _).apply_eq j l hX) γ l y hX
  exact_mod_cast h1

/-- **The coefficients give a formal solution.** -/
theorem solvesFormally (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 (tagExponent mol q D))
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)
    (C : ∀ i t, SeriesCoefficient (Φ i t)) :
    SolvesFormally mol q D L 𝒞 grade lower S fun i s => (C i (grade i - s)).toLog := by
  intro i J l η hη X hX term
  set γ := tagExponent mol q D with hγ'
  set t : ℤ := grade i - J with ht
  have hm := h.leaving_pos
  have hav : ∀ i, e.IsAveraged 𝒞 (u i) := fun i =>
    (h.isConeFunction hWI hS i).isAveraged hγ mol
  have hsize : ∀ i t, (grade i : ℤ) < t → (C i t).size = 0 := fun i t ht =>
    (C i t).size_eq_zero (hΦ.eq_zero ht)
  -- the terms
  have hT : ∀ (i : ι) (s : ℕ) (t : ℤ) (y : Config q), (grade i : ℤ) - s = t →
      term i s y =ᶠ[𝓝 X] (C i t).term γ l y := fun i s t y hs => by
    filter_upwards [hγ.cone.isOpen.mem_nhds hX] with X hX
    exact hΦ.seriesTerm_eq C hs l y hX
  have h1 : ∀ y, ∑ s ∈ Finset.range J, mol.tagOperator D (J - s) (pos y) (term i s y) X =
      ∑ k ∈ Finset.range J, mol.tagOperator D (k + 1) (pos y)
        ((C i (t + (k + 1))).term γ l y) X := fun y => by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [show J - (J - 1 - k) = k + 1 by omega]
    exact tagOperator_congr (hT _ _ _ _ (by omega))
  have h2 : ∀ y, ∀ i' ∈ lower i, ∀ k ∈ Finset.range (grade i - grade i'),
      (if grade i ≤ grade i' + J + k then
        S i i' k X y * term i' (grade i' + J + k - grade i) y X else 0) =
      S i i' k X y * (C i' (t - k)).term γ l y X := fun y i' _ k _ => by
    split_ifs with h3
    · rw [(hT i' _ (t - k) y (by omega)).eq_of_nhds]
    · rw [(C i' (t - k)).term_eq_zero (hsize _ _ (by omega)), mul_zero]
  -- the integrals of the terms
  set c : ℤ → Config m → ℂ := fun t => component (C i t) γ l η with hc
  set A : ℕ → ℂ := fun k => componentMul (C i (t + (k + 1))) γ l η
    (fun X y => (mol.tagMultipole k X (pos y) : ℂ)) X with hA
  set P : ℂ := D * (‖X‖⁻¹ • fderiv ℝ (c (t + 1)) X X +
    ((3 * (m : ℝ) - 1) / (2 * ‖X‖)) • c (t + 1) X) with hP
  set Q : ℂ := 1 / 2 * Δ (c (t + 2)) X with hQ
  have hint : ∀ (i : ι) (κ : ℤ) (s : Config m → Config q → ℂ), IsSplit 𝒞 κ s → ∀ t j,
      Integrable fun y => η y • (s X y * ((C i t).vec j).toFun y) := fun i κ s hs t j =>
    ((hΦ.series i).hasDensities_split hη.memLp hγ (hav i) (C i) hs).1 t X hX j
  have h3 : ∀ k : ℕ, IntegralIs (fun y => η y • mol.tagOperator D (k + 1) (pos y)
      ((C i (t + (k + 1))).term γ l y) X)
      (A k + (if k = 0 then P else 0) - if k = 1 then Q else 0) := fun k => by
    have a1 : IntegralIs _ (A k) :=
      (C i (t + (k + 1))).integralIs_mul_term (φ := η) (hint i (-(k + 1)) _ (by
        have h1 := isSplit_tagMultipole (q := q) mol h.cone hm k
        convert h1 using 1) _) γ l
    match k with
    | 0 =>
      have a2 := (((C i (t + 1)).integralIs_fderiv_term hγ hη.memLp l hX).const_mul (‖X‖⁻¹ : ℝ)).add
        (((C i (t + 1)).integralIs_term hη.memLp γ l X).const_mul
          ((3 * (m : ℝ) - 1) / (2 * ‖X‖) : ℝ))
      simp only [zero_add, ite_true, zero_ne_one, ite_false, sub_zero] at a1 ⊢
      refine (a1.add (a2.const_mul D)).congr (fun y => ?_) ?_
      · simp only [Molecule.tagOperator, Complex.real_smul, ite_true, OfNat.one_ne_ofNat, ite_false]
        push_cast
        ring
      · simp only [hP, hc, Complex.real_smul]
    | 1 =>
      have a2 := ((C i (t + 2)).integralIs_laplacian_term hγ hη.memLp l hX).const_mul (1 / 2 : ℝ)
      have a3 : t + (((1 : ℕ) : ℤ) + 1) = t + 2 := by norm_num
      rw [a3] at a1 ⊢
      refine (a1.sub a2).congr (fun y => ?_) ?_
      · simp only [Molecule.tagOperator, Complex.real_smul]
        norm_num
        ring
      · simp [hQ, hc]
    | k + 2 =>
      refine a1.congr (fun y => ?_) (by simp)
      simp [Molecule.tagOperator]
  have h4 : ∀ i' ∈ lower i, ∀ k ∈ Finset.range (grade i - grade i'),
      IntegralIs (fun y => η y • (S i i' k X y * (C i' (t - k)).term γ l y X))
        (componentMul (C i' (t - k)) γ l η (S i i' k) X) := fun i' hi' k hk =>
    (C i' (t - k)).integralIs_mul_term (hint i' k _ (by
      have h1 := IsSplit.of_isSourceFactor (h.factor i i' hi' k (Finset.mem_range.1 hk))
      exact_mod_cast h1) _) γ l
  have h5 := (((C i t).integralIs_term (memLp_testHamiltonian (mol := mol) (L := L) hη) γ l X).add
    (IntegralIs.sum (s := Finset.range J) fun k _ => h3 k)).sub
      (IntegralIs.sum (s := lower i) fun i' hi' =>
        IntegralIs.sum (s := Finset.range (grade i - grade i')) fun k hk => h4 i' hi' k hk)
  refine (h5.congr (d := 0) (fun y => ?_) ?_).2
  · rw [h1, (hT i J t y rfl).eq_of_nhds, smul_sub, Finset.smul_sum, Finset.smul_sum,
      ← add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk => congrArg (η y • ·) (h2 y i' hi' k hk)
  · have b1 := h.coefficient_equation hWI hS hγ hΦ C hη i J l hX
    have b2 : A J = 0 := (C i _).componentMul_eq_zero (hsize _ _ (by omega)) _ _ _ _ _
    have b3 := (Finset.sum_range_succ A J).symm.trans (Finset.sum_range_succ' A J)
    have b4 : ∑ k ∈ Finset.range J, (A k + (if k = 0 then P else 0) - if k = 1 then Q else 0) =
        ∑ k ∈ Finset.range J, A k + P - Q := by
      have h6 : (if 0 ∈ Finset.range J then P else 0) = P := by
        split_ifs with h0
        · rfl
        · have h1 : c (t + 1) = 0 := (C i _).component_eq_zero (hsize _ _ (by
            rw [Finset.mem_range] at h0
            omega)) _ _ _
          simp [hP, h1]
      have h7 : (if 1 ∈ Finset.range J then Q else 0) = Q := by
        split_ifs with h0
        · rfl
        · have h1 : c (t + 2) = fun _ => 0 := (C i _).component_eq_zero (hsize _ _ (by
            rw [Finset.mem_range] at h0
            omega)) _ _ _
          rw [hQ, h1, InnerProductSpace.laplacian_const]
          simp
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        h6, h7]
    have b5 : A 0 = (D / ‖X‖ * (γ X - (3 * (m : ℝ) - 1) / 2) : ℝ) * c (t + 1) X := by
      have h6 := (C i (t + 1)).componentMul_const
        (r := (D / ‖X‖ * (γ X - (3 * (m : ℝ) - 1) / 2) : ℝ))
        (s := fun X y => (mol.tagMultipole 0 X (pos y) : ℂ)) (X := X) (fun y => by
          rw [tagMultipole_zero h.rate_pos.ne' (hγ.cone.ne_zero X hX)]) γ l η
      have h7 : t + (((0 : ℕ) : ℤ) + 1) = t + 1 := by norm_num
      change componentMul (C i (t + (((0 : ℕ) : ℤ) + 1))) _ _ _ _ _ = _
      rw [h7]
      exact h6
    have b6 : ∑ k ∈ Finset.range J, componentMul (C i (t + (k + 2))) γ l η
        (fun X y => (mol.tagMultipole (k + 1) X (pos y) : ℂ)) X =
          ∑ k ∈ Finset.range J, A (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h7 : t + (((k + 1 : ℕ) : ℤ) + 1) = t + (k + 2) := by
        push_cast
        ring
      change _ = componentMul (C i (t + (((k + 1 : ℕ) : ℤ) + 1))) _ _ _ _ _
      rw [h7]
    rw [b4]
    change component (C i t) γ l _ X + D * (‖X‖⁻¹ • (fderiv ℝ (c (t + 1)) X X +
      γ X • c (t + 1) X)) - 1 / 2 * Δ (c (t + 2)) X +
        ∑ k ∈ Finset.range J, componentMul (C i (t + (k + 2))) γ l η _ X - _ = 0 at b1
    rw [b6] at b1
    simp only [hP, hQ, Complex.real_smul] at b1 ⊢
    rw [b2, b5] at b3
    push_cast at b3 b1 ⊢
    linear_combination -b3 - b1

end IsConeSystem

end MolecularGround
