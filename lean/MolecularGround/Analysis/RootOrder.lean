module

public import MolecularGround.Analysis.LevelForm

/-!
# The order of the poles at a root

Near a root the coefficient `Φₙ` of `λ⁻ⁿ` begins with `w⁻ⁿ`, and its coefficients are functions in
`expDecaying` (`IsGradedSolution.isVectorFamily`).
-/

open MvPowerSeries LaurentSeries

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*}

/-- All coefficients of the series `Θ ψ` begin at `σᵐ` or later, and they are the values of the
functional `ψ` at functions that do not depend on `ψ`. -/
structure IsVectorFamily (m : ℤ)
    (Θ : Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩) : Prop where
  starts : ∀ ψ, StartsAt m (Θ ψ)
  vector : ∀ κ k, ∃ (V : ℕ → expDecaying) (A : ℕ), (∀ a ≥ A, V a = 0) ∧
    ∀ ψ a, ((coeff κ (Θ ψ)).coeff k).coeff a = ψ (V a)

theorem StartsAt.map_polyMap {m : ℤ} {f : MvPowerSeries ι ℂ⸨X⸩} (hf : StartsAt m f) :
    StartsAt m (map polyMap f) := fun κ k hk => by
  rw [coeff_map, polyMap, coeff_laurentMap, hf κ k hk, map_zero]

theorem StartsAt.rootDeriv {m : ℤ} {F : MvPowerSeries ι (Polynomial ℂ)⸨X⸩} (hF : StartsAt m F) :
    StartsAt (m - 2) (coeffMap Rays.rootDeriv F) := fun κ k hk => by
  have h1 := coeff_shiftDeriv logDerivation (1 / 2) (-2) (coeff κ F) (k + 2)
  rw [add_neg_cancel_right, hF κ (k + 2) (by omega), smul_zero, map_zero, add_zero] at h1
  exact h1

namespace IsVectorFamily

variable {m m' : ℤ} {Θ Θ' : Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}

theorem mono (h : IsVectorFamily m Θ) (hm : m' ≤ m) : IsVectorFamily m' Θ :=
  ⟨fun ψ => (h.starts ψ).mono hm, h.vector⟩

theorem congr (h : IsVectorFamily m Θ) (h' : ∀ ψ, Θ' ψ = Θ ψ) : IsVectorFamily m Θ' :=
  funext h' ▸ h

theorem zero :
    IsVectorFamily m (0 : Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩) :=
  ⟨fun _ => StartsAt.zero, fun _ _ => ⟨0, 0, fun _ _ => rfl, fun ψ _ => (map_zero ψ).symm⟩⟩

theorem add (h : IsVectorFamily m Θ) (h' : IsVectorFamily m Θ') :
    IsVectorFamily m (fun ψ => Θ ψ + Θ' ψ) := by
  refine ⟨fun ψ => (h.starts ψ).add (h'.starts ψ), fun κ k => ?_⟩
  obtain ⟨V, A, hV, h1⟩ := h.vector κ k
  obtain ⟨V', A', hV', h2⟩ := h'.vector κ k
  refine ⟨V + V', max A A', fun a ha => ?_, fun ψ a => ?_⟩
  · rw [Pi.add_apply, hV a (le_of_max_le_left ha), hV' a (le_of_max_le_right ha), add_zero]
  · rw [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, h1, h2, Pi.add_apply, map_add]

theorem sum {α : Type*} {s : Finset α}
    {Θ : α → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}
    (h : ∀ x ∈ s, IsVectorFamily m (Θ x)) : IsVectorFamily m (fun ψ => ∑ x ∈ s, Θ x ψ) := by
  have h1 : (fun ψ => ∑ x ∈ s, Θ x ψ) = ∑ x ∈ s, Θ x :=
    funext fun ψ => (Finset.sum_apply _ _ _).symm
  rw [h1]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem neg (h : IsVectorFamily m Θ) : IsVectorFamily m (fun ψ => -Θ ψ) := by
  refine ⟨fun ψ => (h.starts ψ).neg, fun κ k => ?_⟩
  obtain ⟨V, A, hV, h1⟩ := h.vector κ k
  refine ⟨-V, A, fun a ha => by rw [Pi.neg_apply, hV a ha, neg_zero], fun ψ a => ?_⟩
  rw [map_neg, HahnSeries.coeff_neg, Polynomial.coeff_neg, h1, Pi.neg_apply, map_neg]

theorem sub (h : IsVectorFamily m Θ) (h' : IsVectorFamily m Θ') :
    IsVectorFamily m (fun ψ => Θ ψ - Θ' ψ) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

/-- Composition with a linear map of the functions. -/
theorem comp (h : IsVectorFamily m Θ) (B : expDecaying →ₗ[ℂ] expDecaying) :
    IsVectorFamily m (fun ψ => Θ (ψ ∘ₗ B)) := by
  refine ⟨fun ψ => h.starts _, fun κ k => ?_⟩
  obtain ⟨V, A, hV, h1⟩ := h.vector κ k
  exact ⟨fun a => B (V a), A, fun a ha => by beta_reduce; rw [hV a ha, map_zero],
    fun ψ a => h1 _ a⟩

theorem mul (h : IsVectorFamily m Θ) {i : ℤ} {f : MvPowerSeries ι ℂ⸨X⸩} (hf : StartsAt i f) :
    IsVectorFamily (i + m) (fun ψ => map polyMap f * Θ ψ) := by
  classical
  refine ⟨fun ψ => hf.map_polyMap.mul (h.starts ψ), fun κ k => ?_⟩
  choose V A hV h1 using h.vector
  let s := Finset.Icc i (k - m)
  refine ⟨fun a => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal κ, ∑ p ∈ s,
      (coeff x.1 f).coeff p • V x.2 (k - p) a,
    (Finset.HasAntidiagonal.antidiagonal κ).sup fun x => s.sup fun p => A x.2 (k - p),
    fun a ha => Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun p hp => ?_, fun ψ a => ?_⟩
  · have h2 : A x.2 (k - p) ≤ s.sup fun p => A x.2 (k - p) :=
      Finset.le_sup (f := fun p => A x.2 (k - p)) hp
    rw [hV _ _ _ ((h2.trans (Finset.le_sup (f := fun x : (ι →₀ ℕ) × (ι →₀ ℕ) =>
      s.sup fun p => A x.2 (k - p)) hx)).trans ha), smul_zero]
  · rw [coeff_mul, HahnSeries.coeff_sum, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_laurent_mul s, Polynomial.finsetSum_coeff, map_sum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_map, polyMap, coeff_laurentMap, Polynomial.coeff_C_mul, h1, map_smul, smul_eq_mul]
    · intro p hp
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · exact .inl (hf.map_polyMap _ _ hp)
      · exact .inr (h.starts ψ _ _ (by omega))

theorem pderiv (h : IsVectorFamily m Θ) (l : ι) :
    IsVectorFamily m (fun ψ => MvPowerSeries.pderiv l (Θ ψ)) := by
  classical
  refine ⟨fun ψ => (h.starts ψ).pderiv l, fun κ k => ?_⟩
  obtain ⟨V, A, hV, h1⟩ := h.vector (κ + Finsupp.single l 1) k
  refine ⟨fun a => (κ l + 1) • V a, A, fun a ha => by
    beta_reduce
    rw [hV a ha, smul_zero], fun ψ a => ?_⟩
  rw [coeff_pderiv, mul_natCast_add_one, HahnSeries.coeff_nsmul, Pi.smul_apply,
    AddMonoidAlgebra.coeff_smul_apply, h1, map_nsmul]

theorem rootDeriv (h : IsVectorFamily m Θ) :
    IsVectorFamily (m - 2) (fun ψ => coeffMap Rays.rootDeriv (Θ ψ)) := by
  refine ⟨fun ψ => (h.starts ψ).rootDeriv, fun κ k => ?_⟩
  obtain ⟨V, A, hV, h1⟩ := h.vector κ (k + 2)
  refine ⟨fun a => ((1 / 2 : ℂ) * ((k + 2 : ℤ) : ℂ)) • V a + ((a : ℂ) + 1) • V (a + 1), A,
    fun a ha => by
      beta_reduce
      rw [hV a ha, hV (a + 1) (by omega), smul_zero, smul_zero, add_zero],
    fun ψ a => ?_⟩
  have h2 := coeff_shiftDeriv logDerivation (1 / 2) (-2) (coeff κ (Θ ψ)) (k + 2)
  rw [add_neg_cancel_right] at h2
  refine (congrArg (fun p => p.coeff a) h2).trans ?_
  rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, h1]
  change _ + (Polynomial.derivative _).coeff a = _
  rw [Polynomial.coeff_derivative, h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_comm (ψ (V (a + 1)))]

end IsVectorFamily

theorem startsAt_C_algebraMap (c : ℂ) :
    StartsAt 0 (C (algebraMap ℂ ℂ⸨X⸩ c) : MvPowerSeries ι ℂ⸨X⸩) := by
  classical
  intro κ k hk
  rw [coeff_C]
  split_ifs
  · rw [algebraMap_laurent, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hk.ne]
  · exact HahnSeries.coeff_zero

/-! ### The equation of the first order -/

/-- A solution of an equation of the first order begins at `w^{q/2}` if the equation allows it. -/
theorem startsAt_of_rootDeriv {F : MvPowerSeries ι (Polynomial ℂ)⸨X⸩} {θ : MvPowerSeries ι ℂ⸨X⸩}
    (hθ : StartsAt (-1) θ) {q : ℤ} (hq : q ≤ 0)
    (h : StartsAt (q - 2) (coeffMap Rays.rootDeriv F + map polyMap θ * F)) : StartsAt q F := by
  classical
  intro κ
  induction hκ : κ.degree using Nat.strong_induction_on generalizing κ with
  | ind n ih =>
    intro k hk
    have h2 : (0, κ) ∈ Finset.HasAntidiagonal.antidiagonal κ :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add κ)
    refine coeff_eq_zero_of_primitive (α := 1 / 2) (by norm_num) (e := -2)
      (θ := polyMap (constantCoeff θ)) (fun j hj => ?_) hq (fun k hk => ?_) hk
    · rw [polyMap, coeff_laurentMap, ← coeff_zero_eq_constantCoeff_apply, hθ 0 j (by omega),
        map_zero]
    · have h3 := h κ (k + -2) (by omega)
      rw [map_add, coeff_coeffMap, coeff_mul, ← Finset.add_sum_erase _ _ h2, ← add_assoc,
        HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_eq_zero fun x hx => ?_, add_zero,
        coeff_map, coeff_zero_eq_constantCoeff_apply] at h3
      · exact h3
      · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
        have h4 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx2
        have h5 := congrArg Finsupp.degree h4
        rw [_root_.map_add] at h5
        have h6 : x.1.degree ≠ 0 := fun h => hx1 (by
          have h7 := (Finsupp.degree_eq_zero_iff _).1 h
          rw [h7, zero_add] at h4
          exact Prod.ext h7 h4)
        exact coeff_mul_of_lt (i := -1) (j := q) (hθ.map_polyMap _)
          (fun k hk => ih x.2.degree (by omega) x.2 rfl k hk) (by omega)

/-! ### The operators -/

namespace RayOperator

variable [Fintype ι]

/-- The coefficients of the derivatives begin at `σ⁰`. -/
structure IsDerivRegular (O : RayOperator ι ℂ⸨X⸩) : Prop where
  gradient : ∀ a l, StartsAt 0 (O.gradient a l)
  normal : ∀ a, StartsAt 0 (O.normal a)
  halfDiv : StartsAt 0 O.halfDiv

/-- The operators have no poles at the root, except for the multipoles. -/
structure IsRootRegular (O : RayOperator ι ℂ⸨X⸩) : Prop extends O.IsDerivRegular where
  potential : ∀ (p : ℕ) m, 1 ≤ p → StartsAt (1 - 2 * p) ((O.potential p).coeff m)

variable {O : RayOperator ι ℂ⸨X⸩} {m : ℤ}
  {Θ : Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}

theorem IsRootRegular.space (hO : O.IsRootRegular) (h : IsVectorFamily m Θ) (a : ι) :
    IsVectorFamily (m - 2) (fun ψ => O.space polyMap Rays.rootDeriv a (Θ ψ)) :=
  (IsVectorFamily.sum fun l _ => ((h.pderiv l).mul (hO.gradient a l)).mono (by omega)).add
    ((h.rootDeriv.mul (hO.normal a)).mono (by omega))

omit [Fintype ι] in
theorem IsRootRegular.polyAct (hO : O.IsRootRegular) (h : IsVectorFamily m Θ) {p : ℕ}
    (hp : 1 ≤ p) : IsVectorFamily (1 - 2 * p + m)
      (fun ψ => MolecularGround.polyAct mulMap ((O.potential p).map (map polyMap)) Θ ψ) := by
  have h1 : ∀ ψ, MolecularGround.polyAct mulMap ((O.potential p).map (map polyMap)) Θ ψ =
      ∑ x ∈ (O.potential p).support, map polyMap ((O.potential p).coeff x) *
        Θ (ψ ∘ₗ mulMap (MvPolynomial.monomial x 1)) := fun ψ => by
    rw [polyAct_eq_sum (s := (O.potential p).support)]
    · exact Finset.sum_congr rfl fun x _ => by rw [MvPolynomial.coeff_map]
    · intro x hx
      rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.1 hx, map_zero]
  rw [funext h1]
  exact IsVectorFamily.sum fun x _ => (h.comp _).mul (hO.potential p x hp)

/-- The terms with `Φ (n - 2), Φ (n - 3), …`. -/
theorem IsRootRegular.rest (hO : O.IsRootRegular)
    {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩} {n : ℤ}
    (h : ∀ n' ≤ n - 2, IsVectorFamily (-2 * n') (Φ n')) (N : ℕ) :
    IsVectorFamily (-2 * n) (fun ψ => ∑ p ∈ (Finset.Icc 1 N).erase 1,
      MolecularGround.polyAct mulMap ((O.potential p).map (map polyMap)) (Φ (n - p)) ψ -
        C (polyMap (algebraMap ℂ ℂ⸨X⸩ (1 / 2))) *
          ∑ a, O.space polyMap Rays.rootDeriv a (O.space polyMap Rays.rootDeriv a
            (Φ (n - 2) ψ))) := by
  refine (IsVectorFamily.sum fun p hp => ?_).sub ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
    have h3 := (Finset.mem_Icc.1 h2).1
    exact (hO.polyAct (h (n - p) (by omega)) h3).mono (by omega)
  · have h2 := (IsVectorFamily.sum fun a (_ : a ∈ Finset.univ) =>
      hO.space (hO.space (h (n - 2) le_rfl) a) a).mul (startsAt_C_algebraMap (ι := ι) (1 / 2))
    simp only [map_C] at h2
    exact h2.mono (by omega)

/-- The projection onto the level turns every solution into a family with vectors. -/
theorem IsGradedSolution.projection {P S : expDecaying →ₗ[ℂ] expDecaying}
    {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}
    (h : O.IsGradedSolution polyMap Rays.rootDeriv P S Φ) (hP : ∃ (n : ℕ) (a : Fin n → expDecaying)
      (l : Fin n → expDecaying →ₗ[ℂ] ℂ), ∀ f, P f = ∑ i, l i f • a i) {n q : ℤ}
    (hq : ∀ ψ, StartsAt q (Φ n (ψ ∘ₗ P))) : IsVectorFamily q (fun ψ => Φ n (ψ ∘ₗ P)) := by
  refine ⟨hq, fun κ k => ?_⟩
  obtain ⟨N, a, l, hl⟩ := hP
  let Λ : Module.Dual ℂ expDecaying →+ MvPowerSeries ι (Polynomial ℂ)⸨X⸩ :=
    AddMonoidHom.mk' (Φ n) (h.add n)
  have h1 : ∀ ψ : Module.Dual ℂ expDecaying, ψ ∘ₗ P = ∑ i, ψ (a i) • l i := fun ψ =>
    LinearMap.ext fun f => by
      rw [LinearMap.comp_apply, hl, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  refine ⟨fun b => ∑ i, ((coeff κ (Φ n (l i))).coeff k).coeff b • a i,
    Finset.univ.sup fun i => ((coeff κ (Φ n (l i))).coeff k).natDegree + 1, fun b hb => ?_,
    fun ψ b => ?_⟩
  · refine Finset.sum_eq_zero fun i hi => ?_
    have h2 := (Finset.le_sup
      (f := fun i => ((coeff κ (Φ n (l i))).coeff k).natDegree + 1) hi).trans hb
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, zero_smul]
  · have h2 : Φ n (ψ ∘ₗ P) = ∑ i, C (polyMap (algebraMap ℂ ℂ⸨X⸩ (ψ (a i)))) * Φ n (l i) := by
      rw [h1]
      refine (map_sum Λ _ _).trans (Finset.sum_congr rfl fun i _ => h.smul n _ _)
    rw [h2, map_sum, HahnSeries.coeff_sum, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, algebraMap_laurent, polyMap_C, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, Polynomial.coeff_C_mul, map_smul, smul_eq_mul, mul_comm]

/-- The equation in all orders, with a uniform number of multipoles. -/
theorem IsGradedSolution.equation' {P S : expDecaying →ₗ[ℂ] expDecaying}
    {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}
    (h : O.IsGradedSolution polyMap Rays.rootDeriv P S Φ) {n : ℤ} {N : ℕ} (hN : n ≤ N)
    (ψ : Module.Dual ℂ expDecaying) :
    Φ n ψ - Φ n (ψ ∘ₗ P) + O.source polyMap Rays.rootDeriv Φ N n (ψ ∘ₗ (P + S)) = 0 := by
  rcases lt_or_ge n 0 with hn | hn
  · have h1 : ∀ n' ≤ n, Φ n' = 0 := fun n' hn' => funext fun ψ => h.negative n' (by omega) ψ
    have h2 : ∀ a, O.space polyMap Rays.rootDeriv a 0 = 0 := fun a => by
      simp only [space, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have h3 : ∀ p : ℕ, polyAct mulMap ((O.potential p).map (map polyMap)) (Φ (n - p))
        (ψ ∘ₗ (P + S)) = 0 := fun p => by
      rw [h1 (n - p) (by omega)]
      exact Finset.sum_eq_zero fun m _ => mul_zero _
    simp only [source, h1 n le_rfl, h1 (n - 1) (by omega), h1 (n - 2) (by omega), h3,
      Pi.zero_apply, map_zero, h2, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [source_eq h.negative (by exact_mod_cast hN)]
    exact h.equation m ψ

/-- **The order of the poles.** The coefficient of `λ⁻ⁿ` begins with `w⁻ⁿ`. -/
theorem IsGradedSolution.isVectorFamily {mol : Molecule} {b : ℝ}
    {P S : expDecaying →ₗ[ℂ] expDecaying}
    {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries ι (Polynomial ℂ)⸨X⸩}
    {c₁ : MvPowerSeries ι ℂ⸨X⸩} (h : O.IsGradedSolution polyMap Rays.rootDeriv P S Φ)
    (hO : O.IsRootRegular) (hc : O.potential 1 = MvPolynomial.C c₁) (hP : IsReducedPair mol b P S)
    (n : ℤ) : IsVectorFamily (-2 * n) (Φ n) := by
  have h1 : ∀ n < 0, IsVectorFamily (-2 * n) (Φ n) := fun n hn =>
    funext (h.negative n hn) ▸ IsVectorFamily.zero
  rcases lt_or_ge n 0 with hn | hn
  · exact h1 n hn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h2 : ∀ n' < (m : ℤ), IsVectorFamily (-2 * n') (Φ n') := fun n' hn' => by
      rcases lt_or_ge n' 0 with h3 | h3
      · exact h1 n' h3
      · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le h3
        exact ih m' (by exact_mod_cast hn') h3
    have hc₁ : StartsAt (-1) (O.halfDiv + c₁) := by
      have h3 := hO.potential 1 0 le_rfl
      rw [hc, MvPolynomial.coeff_zero_C] at h3
      exact (hO.halfDiv.mono (by norm_num)).add (h3.mono (by norm_num))
    -- the part in the level
    have h3 : ∀ ψ, StartsAt (-2 * (m : ℤ)) (Φ m (ψ ∘ₗ P)) := fun ψ => by
      have h4 := h.equation' (n := m + 1) (N := m + 1) (by push_cast; rfl) (ψ ∘ₗ P)
      have h5 : (ψ ∘ₗ P) ∘ₗ P = ψ ∘ₗ P := LinearMap.ext fun f => congrArg ψ (hP.idem f)
      have h6 : (ψ ∘ₗ P) ∘ₗ (P + S) = ψ ∘ₗ P := LinearMap.ext fun f => congrArg ψ (by
        rw [LinearMap.add_apply, map_add, hP.idem, hP.projection_inverse, add_zero])
      rw [h5, h6, sub_self, zero_add, source_split hc _ (by omega), add_sub_cancel_right] at h4
      refine startsAt_of_rootDeriv hc₁ (by omega) ?_
      rw [eq_neg_of_add_eq_zero_left h4]
      exact ((hO.rest (Φ := Φ) (n := m + 1) (fun n' hn' => h2 n' (by omega))
        (m + 1)).starts _).neg.mono (by omega)
    have h4 := h.projection hP.finiteRank h3
    -- the other part
    have h5 : IsVectorFamily (-2 * (m : ℤ))
        (fun ψ => O.source polyMap Rays.rootDeriv Φ (m + 1) m ψ) := by
      have h6 := h2 (m - 1) (by omega)
      have h7 := ((h6.rootDeriv.mono (m' := -2 * (m : ℤ)) (by omega)).add
        ((h6.mul hc₁).mono (m' := -2 * (m : ℤ)) (by omega))).add
        (hO.rest (Φ := Φ) (n := m) (fun n' hn' => h2 n' (by omega)) (m + 1))
      exact h7.congr fun ψ => source_split hc Φ (by omega) _ ψ
    refine (h4.sub (h5.comp (P + S))).congr fun ψ => ?_
    have h6 := h.equation' (n := m) (N := m + 1) (by push_cast; omega) ψ
    linear_combination h6

/-- The coefficients of the level series. -/
theorem IsGradedSolution.exists_coefficients {d : ℕ} {O : RayOperator (Fin d) ℂ⸨X⸩} {mol : Molecule}
    {b : ℝ} {P S : expDecaying →ₗ[ℂ] expDecaying}
    {Φ : ℤ → Module.Dual ℂ expDecaying → MvPowerSeries (Fin d) (Polynomial ℂ)⸨X⸩}
    {c₁ : MvPowerSeries (Fin d) ℂ⸨X⸩} (h : O.IsGradedSolution polyMap Rays.rootDeriv P S Φ)
    (hO : O.IsRootRegular) (hc : O.potential 1 = MvPolynomial.C c₁) (hP : IsReducedPair mol b P S) :
    ∃ F : ℕ → Coefficients d expDecaying, (∀ (j : ℕ) δ k a (ψ : Module.Dual ℂ expDecaying),
      ψ (F j δ k a) = regroup (fun n => Φ n ψ) j δ k a) ∧
      ∀ j δ k, ∃ A : ℕ, ∀ a ≥ A, F j δ k a = 0 := by
  choose V A hV h1 using fun n => (h.isVectorFamily hO hc hP n).vector
  refine ⟨fun j δ k a => if Even ((j : ℤ) - k) then V ((j - k) / 2) δ k a else 0,
    fun j δ k a ψ => ?_, fun j δ k => ⟨A (((j : ℤ) - k) / 2) δ k, fun a ha => ?_⟩⟩
  · beta_reduce
    rw [regroup]
    split_ifs
    · exact (h1 _ _ _ _ _).symm
    · exact map_zero ψ
  · beta_reduce
    rw [hV _ _ _ _ ha, ite_self]

end RayOperator

end MolecularGround
