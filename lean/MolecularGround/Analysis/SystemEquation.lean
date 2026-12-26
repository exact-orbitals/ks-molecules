module

public import MolecularGround.Analysis.SeriesDensities
public import MolecularGround.Analysis.SystemExpansion

/-!
# The equation of the coefficients

The averages of the functions of a system on a cone have series (`IsConeSystem.exists_series`). The
densities of the coefficients of these series satisfy the equation of the system at each exponent
(`IsConeSystem.coefficient_equation`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)} {e : Division n m q} {γ : Config m → ℝ} {D L : ℝ}
  {mol : Molecule}

lemma memLp_testHamiltonian {η : Config q → ℝ} (hη : IsTest η) :
    MemLp (fun x => mol.hamiltonian η x - L * η x) 2 volume :=
  ((hη.laplacian.memLp.const_mul (-(1 / 2))).add
    hη.hasH1Gradient.memLp_coulombEnergy_smul).sub (hη.memLp.const_mul L)

/-- The equation `(H_q - L) z = f` tested against `η`. -/
lemma pairWith_eq_of_mem_shiftedGraph {η : Config q → ℝ} (hη : IsTest η)
    {p : Decaying q × Decaying q} (hp : p ∈ shiftedGraph mol q L) :
    pairWith _ (memLp_testHamiltonian (mol := mol) (L := L) hη) p.1 = pairWith η hη.memLp p.2 := by
  obtain ⟨v, dv, lv, h, h1, h2⟩ := hp
  rw [(pairWith_eq _ h1.symm).2, (pairWith_eq _ h2.symm).2]
  have i1 := L2Limit.integrable_smul hη.laplacian.memLp h.hasH1Gradient.memLp
  have i2 := L2Limit.integrable_smul hη.memLp h.memLp_laplacian
  have i3 : Integrable fun y => η y • ((mol.coulombEnergy y - L) • v y) := by
    have h3 : MemLp (fun y => (mol.coulombEnergy y - L) • v y) 2 volume := by
      refine ((h.hasH1Gradient.memLp_coulombEnergy_smul (mol := mol)).sub
        (h.hasH1Gradient.memLp.const_smul L)).ae_eq (ae_of_all _ fun y => ?_)
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul]
    exact L2Limit.integrable_smul hη.memLp h3
  have h3 : ∀ y, (mol.hamiltonian η y - L * η y) • v y =
      (-(1 / 2) : ℝ) • (Δ η y • v y) + η y • ((mol.coulombEnergy y - L) • v y) := fun y => by
    simp only [Molecule.hamiltonian]
    module
  have h4 : ∀ y, η y • mol.shifted L v lv y =
      (-(1 / 2) : ℝ) • (η y • lv y) + η y • ((mol.coulombEnergy y - L) • v y) := fun y => by
    simp only [Molecule.shifted]
    module
  have i1' : Integrable fun y => (-(1 / 2) : ℝ) • (Δ η y • v y) := i1.smul (-(1 / 2) : ℝ)
  have i2' : Integrable fun y => (-(1 / 2) : ℝ) • (η y • lv y) := i2.smul (-(1 / 2) : ℝ)
  simp only [h3, h4]
  rw [integral_add i1' i3, integral_add i2' i3, integral_smul, integral_smul, h.weak η hη]

namespace IsConeSystem

variable {ι : Type} {grade : ι → ℕ} {lower : ι → Finset ι}
  {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- The series of the averages of the functions of a system. -/
structure HasSystemSeries (e : Division n m q) (hγ : IsConeExponent 𝒞 γ) (D : ℝ) (grade : ι → ℕ)
    (u : ι → Config n → ℂ) (Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q) : Prop where
  series : ∀ i, HasSeries (decayScale q) (e.family hγ D (u i)) (Φ i)
  order : ∀ i, HasOrder (decayScale q) 𝒞 (e.family hγ D (u i)) (grade i)

lemma HasSystemSeries.eq_zero {hγ : IsConeExponent 𝒞 γ}
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (h : HasSystemSeries e hγ D grade u Φ) {i : ι}
    {t : ℤ} (ht : grade i < t) : Φ i t = 0 :=
  (h.series i).eq_zero_of_order (τ := grade i) (by exact_mod_cast h.order i) ht

theorem exists_series (hWI : WeightedIdentity) (hS : StayingEstimate) (hC : CommonWeight)
    (hK : KernelEstimate) (h : IsConeSystem mol e D L 𝒞 grade lower S u) :
    ∃ Φ,
      HasSystemSeries e (isConeExponent_tagExponent mol q D h.cone h.leaving_pos) D grade u Φ := by
  obtain ⟨b₀, hb₀, h1⟩ := hC.exists_hasSolutionWeight mol h.staying_le h.energy_neg
  obtain ⟨T, hT, b, -, hb⟩ := hK.exists_kernelScale hb₀ h1
  have h2 := h.expansion hWI hS hT fun j => ⟨b j, hb j⟩
  choose Φ hΦ using fun i => HasSeries.exists_of_expansions (h2 i).2
  exact ⟨Φ, hΦ, fun i => (h2 i).1⟩

end IsConeSystem

/-- The terms of the Coulomb energy up to the order `H`. -/
lemma IsConeFunction.remainder_sum {v : Config n → ℂ} (hu : IsConeFunction e D 𝒞 v)
    (h : IsConeExponent 𝒞 γ) (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) (H : ℕ) (l : ℝ)
    (a : OpenTest 𝒞) :
    e.family h D (fun x => mol.tagRemainder e 𝒞 1 x • v x) l a =
      ∑ k ∈ Finset.range H, e.family h D
        (fun x => (mol.tagMultipole (k + 1) (e.leaving x) (pos (e.staying x)) : ℂ) * v x) l a +
      e.family h D (fun x => mol.tagRemainder e 𝒞 (H + 1) x • v x) l a := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    exact (hu.remainder_succ h mol h𝒞 hm (H + 1)).2 _

namespace IsConeSystem

variable {ι : Type} {grade : ι → ℕ} {lower : ι → Finset ι}
  {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- The density of a component, as a function on the cone with the weight of the series. -/
def component {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ) (γ : Config m → ℝ) (l : ℝ)
    (φ : Config q → ℝ) (X : Config m) : ℂ :=
  seriesWeight γ l X • ∑ j, C.factor j l X * ∫ y, φ y • (C.vec j).toFun y

/-- The same with a factor that depends on `X` and `y`. -/
def componentMul {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ) (γ : Config m → ℝ)
    (l : ℝ) (φ : Config q → ℝ) (s : Config m → Config q → ℂ) (X : Config m) : ℂ :=
  seriesWeight γ l X • ∑ j, C.factor j l X * ∫ y, φ y • (s X y * (C.vec j).toFun y)

lemma component_eq {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ) (γ : Config m → ℝ)
    (l : ℝ) {φ : Config q → ℝ} (hφ : MemLp φ 2 volume) :
    component C γ l φ =
      fun X => seriesWeight γ l X • ∑ j, C.factor j l X * pairWith φ hφ (C.vec j) := by
  simp only [pairWith_apply]
  rfl

/-- **The equation of the coefficients.** -/
theorem coefficient_equation (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S u) (hγ : IsConeExponent 𝒞 (tagExponent mol q D))
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)
    (C : ∀ i t, SeriesCoefficient (Φ i t)) {η : Config q → ℝ} (hη : IsTest η) (i : ι) (J : ℕ)
    (l : ℝ) {X : Config m} (hX : X ∈ 𝒞) :
    let γ := tagExponent mol q D
    let t : ℤ := grade i - J
    component (C i t) γ l (fun y => mol.hamiltonian η y - L * η y) X +
      D * (‖X‖⁻¹ • (fderiv ℝ (component (C i (t + 1)) γ l η) X X +
        γ X • component (C i (t + 1)) γ l η X)) -
      1 / 2 * Δ (component (C i (t + 2)) γ l η) X +
      ∑ k ∈ Finset.range J, componentMul (C i (t + (k + 2))) γ l η
        (fun X y => (mol.tagMultipole (k + 1) X (pos y) : ℂ)) X -
      ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
        componentMul (C i' (t - k)) γ l η (S i i' k) X = 0 := by
  intro γ t
  have hm := h.leaving_pos
  have h𝒞 := hγ.cone.isOpen
  have hu := h.isConeFunction hWI hS
  have hav : ∀ i, e.IsAveraged 𝒞 (u i) := fun i => (hu i).isAveraged hγ mol
  set B₁ := pairWith _ (memLp_testHamiltonian (mol := mol) (L := L) hη) with hB₁
  set B₀ := pairWith η hη.memLp with hB₀
  have sB₀ : IsScaleMap (decayScale q) .scalar B₀ := isScaleMap_pairWith _
  have sB₁ : IsScaleMap (decayScale q) .scalar B₁ := isScaleMap_pairWith _
  set I := e.family hγ D (u i) with hI
  -- the series of the terms
  have s1 := (hΦ.series i).map sB₁
  have s2 :=
    (((hΦ.series i).comp_testOp (OpenTest.isTestOp_divergence hγ.cone)).map sB₀).exp_pow_smul
    (-1) 0 D
  have s3 := (((hΦ.series i).comp_testOp hγ.isTestOp_twistedLaplacian).map sB₀).exp_pow_smul
    (-2) 0 (1 / 2)
  have s4 := (((hΦ.series i).comp_testOp hγ.isTestOp_twistedLaplacian₁).map sB₀).exp_pow_smul
    (-2) 1 (1 / 2)
  have s5 := (((hΦ.series i).comp_testOp hγ.isTestOp_twistedLaplacian₂).map sB₀).exp_pow_smul
    (-2) 2 (1 / 2)
  have hsplit : ∀ k : ℕ, IsSplit 𝒞 ((-(k + 2) : ℤ) : ℝ)
      fun X y => (mol.tagMultipole (k + 1) X (pos y) : ℂ) := fun k => by
    have h1 := isSplit_tagMultipole (q := q) mol h.cone hm (k + 1)
    convert h1 using 1
    push_cast
    ring
  have hsplit' : ∀ k : ℕ, HasDensities (fun l a => B₀ (e.family hγ D
      (fun x => (mol.tagMultipole (k + 1) (e.leaving x) (pos (e.staying x)) : ℂ) * u i x) l a))
      fun t l X => ∑ j, (C i (t + (k + 2))).factor j l X *
        ∫ y, η y • ((mol.tagMultipole (k + 1) X (pos y) : ℂ) *
          ((C i (t + (k + 2))).vec j).toFun y) := fun k => by
    obtain ⟨A, h1, h2⟩ :=
      ((hΦ.series i).hasDensities_split hη.memLp hγ (hav i) (C i) (hsplit k)).2
    refine ⟨A, h1, fun t l => ?_⟩
    have h3 := h2 t l
    beta_reduce at h3
    rw [sub_neg_eq_add] at h3
    exact h3
  choose AM hAM hAM' using hsplit'
  have hsrc : ∀ i' ∈ lower i, ∀ k ∈ Finset.range (grade i - grade i'),
      IsSplit 𝒞 ((k : ℤ) : ℝ) (S i i' k) := fun i' hi' k hk => by
    have h1 := IsSplit.of_isSourceFactor (h.factor i i' hi' k (Finset.mem_range.1 hk))
    exact_mod_cast h1
  have hsrc' : ∀ i' k, ∃ A : ℤ → ℝ → OpenTest 𝒞 → ℂ, i' ∈ lower i →
      k ∈ Finset.range (grade i - grade i') → HasSeries .scalar (fun l a => B₀
        (e.family hγ D (fun x => S i i' k (e.leaving x) (e.staying x) * u i' x) l a)) A ∧
      ∀ t l, IsDensity (A t l) fun X => ∑ j, (C i' (t - k)).factor j l X *
        ∫ y, η y • (S i i' k X y * ((C i' (t - k)).vec j).toFun y) := by
    intro i' k
    by_cases hi' : i' ∈ lower i ∧ k ∈ Finset.range (grade i - grade i')
    · obtain ⟨A, h1, h2⟩ := ((hΦ.series i').hasDensities_split hη.memLp hγ (hav i') (C i')
        (hsrc i' hi'.1 k hi'.2)).2
      exact ⟨A, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi'⟩
  choose AS hAS using hsrc'
  have s6 := HasSeries.sum fun k (_ : k ∈ Finset.range J) => hAM k
  have s7 := HasSeries.sum fun i' (hi' : i' ∈ lower i) => HasSeries.sum
    fun k (hk : k ∈ Finset.range (grade i - grade i')) => (hAS i' k hi' hk).1
  have sT := (((((s1.sub s2).sub s3).sub s4).sub s5).add s6).sub s7
  -- the equation of the averages
  have hZ : HasOrder .scalar 𝒞 (fun l a => -B₀ (e.family hγ D
      (fun x => mol.tagRemainder e 𝒞 (J + 1) x • u i x) l a)) ((t - 1 : ℤ) : ℝ) := by
    have h1 : HasOrder (decayScale q) 𝒞
        (e.family hγ D fun x => mol.tagRemainder e 𝒞 (J + 1) x • u i x) ((t - 1 : ℤ) : ℝ) :=
      fun K hK hK𝒞 => ((hu i).remainder_order hγ mol h.cone hm hK hK𝒞
        (fun K' hK' hK'K => hΦ.order i K' hK' (hK'K.trans hK𝒞)) J.succ_ne_zero).mono (by
          simp only [t]
          push_cast
          linarith) K hK subset_rfl
    exact (h1.map sB₀).neg
  have h0 := sT.eq_zero_of_order (hZ.congr fun l hl a => ?_) (sub_one_lt t)
  swap
  · have h1 := pairWith_eq_of_mem_shiftedGraph hη ((hu i).family_equation h.cone hm
      h.rate_pos.ne' (h.equation i) (h.avg_source hWI hS hγ i).1 l a)
    have h2 := (hu i).remainder_sum (mol := mol) hγ h.cone hm J l a
    have h3 := (h.avg_source hWI hS hγ i).2 l a
    have h4 : ((D * Real.exp (-l) : ℝ) : ℂ) =
        (D : ℂ) * ((Real.exp (((-1 : ℤ) : ℝ) * l) * l ^ 0 : ℝ) : ℂ) := by
      push_cast
      ring_nf
    simp only [Division.restFamily] at h1
    rw [h2, h3, h4] at h1
    simp only [map_add, map_sub, map_smul, _root_.map_sum] at h1
    beta_reduce
    rw [hB₁, h1]
    abel
  -- the densities
  have h1 := fun a => congrFun (congrFun h0 l)
    (OpenTest.mul h𝒞 (hγ.contDiffOn_seriesWeight l) a)
  have d1 := ((C i t).isDensity B₁ h𝒞 l).mul h𝒞 (hγ.contDiffOn_seriesWeight l)
  have d2 := (((C i (t + 1)).isDensity B₀ h𝒞 l).divergence_seriesWeight hγ l).const_mul D
  have d3 := (((C i (t + 2)).isDensity B₀ h𝒞 l).twistedLaplacian_seriesWeight hγ l).const_mul
    (1 / 2)
  have d4 := IsDensity.sum (s := Finset.range J) h𝒞 fun k _ =>
    (hAM' k t l).mul h𝒞 (hγ.contDiffOn_seriesWeight l)
  have d5 := IsDensity.sum (s := lower i) h𝒞 fun i' hi' =>
    IsDensity.sum (s := Finset.range (grade i - grade i')) h𝒞 fun k hk =>
      ((hAS i' k hi' hk).2 t l).mul h𝒞 (hγ.contDiffOn_seriesWeight l)
  have h2 := ((((d1.sub h𝒞 d2).sub h𝒞 d3).add h𝒞 d4).sub h𝒞 d5).eq_zero h𝒞 (fun a => ?_) X hX
  swap
  · refine Eq.trans ?_ (h1 a)
    rw [((C i (t + 2)).isDensity B₀ h𝒞 l).map_add_smul h𝒞,
      ((C i (t + 2)).isDensity B₀ h𝒞 l).map_add_smul h𝒞]
    simp only [pow_zero, Complex.ofReal_one, mul_one, pow_one, smul_eq_mul, sub_neg_eq_add]
    push_cast
    ring
  refine Eq.trans ?_ h2
  simp only [component_eq _ _ _ hη.memLp, component_eq _ _ _ (memLp_testHamiltonian hη),
    componentMul, γ, mul_neg, sub_neg_eq_add]
  rfl

end IsConeSystem

end MolecularGround
