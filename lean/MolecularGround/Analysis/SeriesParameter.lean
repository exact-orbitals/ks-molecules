module

public import MolecularGround.Analysis.Elimination
public import MolecularGround.Analysis.SeriesFamilies

/-!
# Solutions at one value of `t`

A solution of the equation at the root is given for one number `t₀`. If `t₀` is not one of finitely
many exceptions, it is the value at `t = t₀` of a solution that is a series in `t`. The conditions
that some linear functional vanishes carry over (`exists_series_of_value`).
-/

open Filter

@[expose] public noncomputable section

namespace MolecularGround

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {P S : E →ₗ[ℂ] E} {d : ℕ}
  {B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E} {L : ℕ → LevelOperator d}

/-- The equation of the series up to the step `j`, with the bounds that make all sums finite. -/
structure IsSeriesSolution (P S : E →ₗ[ℂ] E) (B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E)
    (L : ℕ → LevelOperator d) (f : ℕ → ℤ → Coefficients d E) : Prop where
  equation : ∀ j r δ k a, firstOperator P S (f j r δ) k a =
    -(P (seriesSource B L f j r δ k a) + S (seriesSource B L f j r δ k a))
  bddBelow : ∀ j, ∀ᶠ N : ℤ in atBot, ∀ r < N, f j r = 0
  growth : ∀ j, ∀ᶠ C : ℤ in atTop, ∀ r δ k a, C < k + 2 * |r| → f j r δ k a = 0
  log : ∀ j r δ, ∀ᶠ A : ℕ in atTop, ∀ k, ∀ a ≥ A, f j r δ k a = 0

theorem IsFamily.isSeriesSolution {c : ℕ → (Fin d →₀ ℕ) → E} {f : ℕ → ℤ → Coefficients d E}
    (h : ∀ j, IsFamily P S B L c f j) : IsSeriesSolution P S B L f :=
  ⟨fun j => (h j).equation, fun j => (h j).bddBelow, fun j => (h j).growth, fun j => (h j).log⟩

/-- The first series is constant in `s`, with values in the range of `P`. -/
theorem IsSeriesSolution.leading (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) {f : ℕ → ℤ → Coefficients d E} (hf : IsSeriesSolution P S B L f)
    (r : ℤ) (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) :
    f 0 r δ k a = if k = 0 ∧ a = 0 then P (f 0 r δ 0 0) else 0 := by
  obtain ⟨C, hC⟩ := (hf.growth 0).exists
  obtain ⟨A, hA⟩ := (hf.log 0 r δ).exists
  refine eq_of_firstOperator_eq_zero hPP hSP hPS (N := C) (fun k hk a => hC _ _ _ _ ?_)
    (fun k => ⟨A, hA k⟩) (fun k a => ?_) k a
  · have := abs_nonneg r
    omega
  · rw [hf.equation]
    simp [seriesSource]

/-- The operator of the first equation as a linear map. -/
def firstMap (P S : E →ₗ[ℂ] E) : (ℤ → ℕ → E) →ₗ[ℂ] ℤ → ℕ → E where
  toFun f k a := firstOperator P S f k a
  map_add' f g := by
    funext k a
    have h : seriesDeriv 0 (f + g) k a = seriesDeriv 0 f k a + seriesDeriv 0 g k a :=
      congrFun₂ (seriesD.map_add f g) k a
    simp only [firstOperator, h, Pi.add_apply, map_add]
    module
  map_smul' c f := by
    funext k a
    have h : seriesDeriv 0 (c • f) k a = c • seriesDeriv 0 f k a :=
      congrFun₂ (seriesD.map_smul c f) k a
    simp only [firstOperator, h, Pi.smul_apply, map_smul, RingHom.id_apply]
    module

theorem termMap_finite (hB : B 0 = 0) (hL : IsLevelOperator L) {f : ℕ → ℤ → Coefficients d E}
    {j : ℕ} (hf : ∀ᶠ N : ℤ in atBot, ∀ r < N, f j r = 0) (i : ℕ) (r : ℤ) (δ : Fin d →₀ ℕ) (k : ℤ)
    (a : ℕ) :
    (Function.support fun x => termMap x (B (L i x)) (f j (r - x.tPower)) δ k a).Finite := by
  obtain ⟨N, hN⟩ := hf.exists
  obtain ⟨T, hT⟩ := exists_terms hL N i r δ
  refine T.finite_toSet.subset fun x hx => (hT x).2 ?_
  have h1 : x.jetPower ≤ δ := by_contra fun h => hx (termMap_eq_zero h k a)
  refine ⟨fun h => hx ?_, h1, by_contra fun h => hx ?_⟩
  · beta_reduce
    rw [termMap_apply h1, h, hB, LinearMap.zero_apply, smul_zero]
  · beta_reduce
    rw [hN _ (not_le.1 h), map_zero]
    rfl

/-- Linear combinations of solutions, multiplied by powers of `t`, are solutions. -/
theorem IsSeriesSolution.sum (hB : B 0 = 0) (hL : IsLevelOperator L) {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℤ → Coefficients d E} (hf : ∀ i, IsSeriesSolution P S B L (f i)) (c : ι → ℂ)
    (m : ι → ℤ) : IsSeriesSolution P S B L fun j r => ∑ i ∈ s, c i • f i j (r - m i) := by
  refine ⟨fun j r δ k a => ?_, fun j => ?_, fun j => ?_, fun j r δ => ?_⟩
  · have h1 : seriesSource B L (fun j r => ∑ i ∈ s, c i • f i j (r - m i)) j r δ k a =
        ∑ i ∈ s, c i • seriesSource B L (f i) j (r - m i) δ k a := by
      simp only [seriesSource, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h2 : ∀ (i : ι) (x : OperatorExponents d), r - x.tPower - m i = r - m i - x.tPower :=
        fun i x => sub_right_comm _ _ _
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, h2]
      rw [finsum_sum_comm]
      · exact Finset.sum_congr rfl fun i _ => (smul_finsum _ _).symm
      · exact fun i _ => (termMap_finite hB hL ((hf i).bddBelow (j - l)) l (r - m i) δ k a).subset
          fun x hx h => hx (by simp [h])
    have h2 : firstOperator P S ((∑ i ∈ s, c i • f i j (r - m i)) δ) k a =
        ∑ i ∈ s, c i • firstOperator P S (f i j (r - m i) δ) k a := by
      have h3 : (∑ i ∈ s, c i • f i j (r - m i)) δ = ∑ i ∈ s, c i • f i j (r - m i) δ := by
        simp [Finset.sum_apply]
      rw [h3]
      refine (congrFun₂ (map_sum (firstMap P S) _ s) k a).trans ?_
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [h2, h1, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).equation, map_smul, map_smul, ← smul_add, smul_neg]
  · obtain ⟨N, hN⟩ := ((eventually_all_finset s).2 fun i _ => (hf i).bddBelow j).exists
    obtain ⟨M, hM⟩ := ((eventually_all_finset s).2 fun i _ => eventually_le_atBot (m i)).exists
    refine eventually_atBot.2 ⟨N + M, fun N' hN' r hr => Finset.sum_eq_zero fun i hi => ?_⟩
    rw [hN i hi _ (by have := hM i hi; omega), smul_zero]
  · obtain ⟨C, hC⟩ := ((eventually_all_finset s).2 fun i _ => (hf i).growth j).exists
    obtain ⟨M, hM⟩ := ((eventually_all_finset s).2 fun i _ => eventually_ge_atTop |m i|).exists
    refine eventually_atTop.2 ⟨C + 2 * M, fun C' hC' r δ k a h => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 := abs_add_le (r - m i) (m i)
    rw [sub_add_cancel] at h1
    rw [hC i hi _ _ _ _ (by have := hM i hi; omega), smul_zero]
  · filter_upwards [(eventually_all_finset s).2 fun i _ => (hf i).log j (r - m i) δ]
      with A hA k a ha
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [hA i hi k a ha, smul_zero]

/-! ### The value at `t = t₀` -/

/-- A linear functional that sees only the powers `s^{k/2}` with `k ≥ K` commutes with the sum
over the powers of `t`. -/
theorem map_value {E' : Type*} [AddCommGroup E'] [Module ℂ E'] {t₀ : ℂ}
    {f : ℤ → Coefficients d E} {C : ℤ} (hf : ∀ r δ k a, C < k + 2 * |r| → f r δ k a = 0)
    (Λ : Coefficients d E →ₗ[ℂ] E') (K : ℤ)
    (hΛ : ∀ W, (∀ δ, ∀ k ≥ K, ∀ a, W δ k a = 0) → Λ W = 0) :
    (Function.support fun r => t₀ ^ r • Λ (f r)).Finite ∧
      Λ (fun δ k a => ∑ᶠ r, t₀ ^ r • f r δ k a) = ∑ᶠ r, t₀ ^ r • Λ (f r) := by
  have h1 : ∀ r ∉ Finset.Icc (-(|C| + |K|)) (|C| + |K|), ∀ δ, ∀ k ≥ K, ∀ a, f r δ k a = 0 :=
    fun r hr δ k hk a => hf r δ k a (by
      have h2 : |C| + |K| < |r| := by
        rw [Finset.mem_Icc, ← abs_le, not_le] at hr
        exact hr
      have h3 := le_abs_self C
      have h4 := neg_abs_le K
      have h5 := abs_nonneg C
      have h6 := abs_nonneg K
      omega)
  set R := Finset.Icc (-(|C| + |K|)) (|C| + |K|)
  have h2 : ∀ r, r ∉ R → t₀ ^ r • Λ (f r) = 0 := fun r hr => by rw [hΛ _ (h1 r hr), smul_zero]
  have h3 : (Function.support fun r => t₀ ^ r • Λ (f r)) ⊆ R := fun r hr =>
    by_contra fun h => hr (h2 r h)
  refine ⟨R.finite_toSet.subset h3, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h3, ← sub_eq_zero]
  have h4 : ∑ r ∈ R, t₀ ^ r • Λ (f r) = Λ (∑ r ∈ R, t₀ ^ r • f r) := by simp
  rw [h4, ← map_sub]
  refine hΛ _ fun δ k hk a => ?_
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rw [finsum_eq_sum_of_support_subset (s := R), sub_self]
  exact fun r hr => by_contra fun h => hr (by
    beta_reduce
    rw [h1 r h δ k hk a, smul_zero])

/-- The terms `∑ L_i f_{j-i}` of the equation at `t = t₀`. -/
def valueSource (B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E) (L : ℕ → LevelOperator d) (t₀ : ℂ)
    (F : ℕ → Coefficients d E) (j : ℕ) (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) : E :=
  ∑ i ∈ Finset.Icc 1 j, ∑ᶠ x, t₀ ^ x.tPower • termMap x (B (L i x)) (F (j - i)) δ k a

/-- Finitely many terms of an operator matter for a coefficient of a series that ends at `C`. -/
theorem exists_growth_terms (hL : IsLevelOperator L)
    (hG : ∀ i, ∀ᶠ C : ℤ in atTop, ∀ x, L i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C) (i : ℕ)
    (δ : Fin d →₀ ℕ) (K : ℤ) : ∃ X : Finset (OperatorExponents d), ∀ x,
      L i x ≠ 0 → x.jetPower ≤ δ → K ≤ x.sPower → x ∈ X := by
  obtain ⟨C, hC⟩ := (hG i).exists
  have h1 : (⋃ q ∈ Finset.Icc (-(C - K)) (C - K) ×ˢ Finset.Iic δ,
      {x | L i x ≠ 0 ∧ x.tPower = q.1 ∧ x.jetPower = q.2}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun q _ => hL.finite i q.1 q.2
  refine ⟨h1.toFinset, fun x hx hxδ hK => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
  refine ⟨(x.tPower, x.jetPower), ?_, hx, rfl, rfl⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Iic, ← abs_le]
  have h2 := hC x hx
  have h3 := abs_nonneg x.tPower
  refine ⟨?_, hxδ⟩
  change |x.tPower| ≤ C - K
  omega

/-- **The value of a solution.** -/
theorem IsSeriesSolution.value (hB : B 0 = 0) (hL : IsLevelOperator L)
    (hG : ∀ i, ∀ᶠ C : ℤ in atTop, ∀ x, L i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C) {t₀ : ℂ}
    (ht₀ : t₀ ≠ 0) {f : ℕ → ℤ → Coefficients d E} (hf : IsSeriesSolution P S B L f)
    {F : ℕ → Coefficients d E} (hF : ∀ j δ k a, F j δ k a = ∑ᶠ r, t₀ ^ r • f j r δ k a) (j : ℕ)
    (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) : firstOperator P S (F j δ) k a =
      -(P (valueSource B L t₀ F j δ k a) + S (valueSource B L t₀ F j δ k a)) := by
  have hF' : ∀ j, F j = fun δ k a => ∑ᶠ r, t₀ ^ r • f j r δ k a := fun j => by
    funext δ k a
    exact hF j δ k a
  -- the terms of the source
  have h1 : ∀ i x,
      (Function.support fun r => t₀ ^ r • termMap x (B (L i x)) (f (j - i) r) δ k a).Finite ∧
      termMap x (B (L i x)) (F (j - i)) δ k a =
        ∑ᶠ r, t₀ ^ r • termMap x (B (L i x)) (f (j - i) r) δ k a := fun i x => by
    obtain ⟨C, hC⟩ := (hf.growth (j - i)).exists
    rw [hF']
    refine map_value hC (LinearMap.proj a ∘ₗ LinearMap.proj k ∘ₗ LinearMap.proj δ ∘ₗ
      termMap x (B (L i x))) (k - x.sPower) fun W hW => ?_
    change termMap x (B (L i x)) W δ k a = 0
    by_cases h : x.jetPower ≤ δ
    · rw [termMap_apply h, seriesD_pow_eq_zero (N := k - x.sPower - 1)
        (fun k' hk' a => hW _ k' (by omega) a) _ _ (by omega), map_zero, smul_zero]
    · exact termMap_eq_zero h k a
  have h2 : ∀ i, (Function.support fun r => t₀ ^ r •
        ∑ᶠ x, termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a).Finite ∧
      ∑ᶠ x, t₀ ^ x.tPower • termMap x (B (L i x)) (F (j - i)) δ k a =
        ∑ᶠ r, t₀ ^ r • ∑ᶠ x, termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a := fun i => by
    obtain ⟨C, hC⟩ := (hf.growth (j - i)).exists
    obtain ⟨X, hX⟩ := exists_growth_terms hL hG i δ (k - C)
    have h3 : ∀ x r, termMap x (B (L i x)) (f (j - i) r) δ k a ≠ 0 → x ∈ X := fun x r hx => by
      have h4 : x.jetPower ≤ δ := by_contra fun h => hx (termMap_eq_zero h k a)
      refine hX x (fun h => hx ?_) h4 (by_contra fun h => hx ?_)
      · rw [termMap_apply h4, h, hB, LinearMap.zero_apply, smul_zero]
      · rw [termMap_apply h4, seriesD_pow_eq_zero (N := C) (fun k' hk' a => hC _ _ k' a (by
          have := abs_nonneg r
          omega)) _ _ (by omega), map_zero, smul_zero]
    have h4 : ∀ r, t₀ ^ r • ∑ᶠ x, termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a =
        ∑ x ∈ X, t₀ ^ r • termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a := fun r => by
      rw [finsum_eq_sum_of_support_subset _ fun x hx => h3 x _ hx, Finset.smul_sum]
    have h5 : ∀ x, (Function.support fun r => t₀ ^ r •
          termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a).Finite ∧
        t₀ ^ x.tPower • termMap x (B (L i x)) (F (j - i)) δ k a =
          ∑ᶠ r, t₀ ^ r • termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a := fun x => by
      have h6 : ∀ r, t₀ ^ r • termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a =
          t₀ ^ x.tPower • t₀ ^ (r - x.tPower) •
            termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a := fun r => by
        rw [smul_smul, ← zpow_add₀ ht₀, add_sub_cancel]
      refine ⟨((h1 i x).1.preimage (Equiv.subRight x.tPower).injective.injOn).subset
        fun r hr h => hr ?_, ?_⟩
      · beta_reduce
        rw [h6]
        exact (congrArg _ h).trans (smul_zero _)
      · rw [(h1 i x).2, smul_finsum, finsum_congr h6]
        exact (finsum_comp_equiv (Equiv.subRight x.tPower)).symm
    simp only [h4]
    refine ⟨(X.finite_toSet.biUnion fun x _ => (h5 x).1).subset fun r hr => ?_, ?_⟩
    · by_contra h
      simp only [Set.mem_iUnion, not_exists, Function.notMem_support] at h
      exact hr (Finset.sum_eq_zero fun x hx => h x hx)
    · rw [finsum_sum_comm _ _ fun x _ => (h5 x).1, finsum_eq_sum_of_support_subset (s := X)]
      · exact Finset.sum_congr rfl fun x _ => (h5 x).2
      · refine fun x hx => by_contra fun h => hx ?_
        beta_reduce
        rw [(h5 x).2]
        refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
        rw [not_not.1 (mt (h3 x _) h), smul_zero]
  have h3 : (Function.support fun r => t₀ ^ r • seriesSource B L f j r δ k a).Finite ∧
      valueSource B L t₀ F j δ k a = ∑ᶠ r, t₀ ^ r • seriesSource B L f j r δ k a := by
    simp only [seriesSource, Finset.smul_sum]
    refine ⟨((Finset.Icc 1 j).finite_toSet.biUnion fun i _ => (h2 i).1).subset fun r hr => ?_, ?_⟩
    · by_contra h
      simp only [Set.mem_iUnion, not_exists, Function.notMem_support] at h
      exact hr (Finset.sum_eq_zero fun i hi => h i hi)
    · rw [finsum_sum_comm _ _ fun i _ => (h2 i).1]
      exact Finset.sum_congr rfl fun i _ => (h2 i).2
  obtain ⟨C, hC⟩ := (hf.growth j).exists
  have h4 := (map_value (t₀ := t₀) hC (LinearMap.proj a ∘ₗ LinearMap.proj k ∘ₗ firstMap P S ∘ₗ
    LinearMap.proj δ) k fun W hW => by
      change firstOperator P S (W δ) k a = 0
      rw [firstOperator, seriesDeriv_zero_apply, hW δ k le_rfl, hW δ (k + 2) (by omega),
        hW δ (k + 2) (by omega)]
      simp).2
  rw [← hF'] at h4
  refine h4.trans ?_
  have h5 : ∀ e, -(P e + S e) = (-(P + S)) e := fun e => rfl
  rw [h5, h3.2]
  refine Eq.trans (finsum_congr fun r => ?_) (map_finsum (-(P + S)) h3.1).symm
  rw [map_smul]
  exact congrArg _ (hf.equation j r δ k a)

/-- A solution at `t = t₀` up to the order `J`. -/
structure IsValueSolution (P S : E →ₗ[ℂ] E) (B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E)
    (L : ℕ → LevelOperator d) (t₀ : ℂ) (J : ℕ) (F : ℕ → Coefficients d E) : Prop where
  equation : ∀ j δ, j + ∑ i, δ i ≤ J → ∀ k a, firstOperator P S (F j δ) k a =
    -(P (valueSource B L t₀ F j δ k a) + S (valueSource B L t₀ F j δ k a))
  power : ∀ j δ, j + ∑ i, δ i ≤ J → ∃ N : ℤ, ∀ k > N, ∀ a, F j δ k a = 0
  log : ∀ j δ, j + ∑ i, δ i ≤ J → ∀ k, ∃ A : ℕ, ∀ a ≥ A, F j δ k a = 0

/-- **Uniqueness.** The constants in the range of `P` determine a solution at `t = t₀`. -/
theorem IsValueSolution.eq (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) (hB : B 0 = 0) (hL : IsLevelOperator L) {t₀ : ℂ} {J : ℕ}
    {F F' : ℕ → Coefficients d E} (hF : IsValueSolution P S B L t₀ J F)
    (hF' : IsValueSolution P S B L t₀ J F')
    (h : ∀ j δ, j + ∑ i, δ i ≤ J → P (F j δ 0 0) = P (F' j δ 0 0)) (j : ℕ) :
    ∀ δ, j + ∑ i, δ i ≤ J → F j δ = F' j δ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro δ hδ
  have h1 : ∀ k a, valueSource B L t₀ F j δ k a = valueSource B L t₀ F' j δ k a := fun k a => by
    refine Finset.sum_congr rfl fun i hi => finsum_congr fun x => ?_
    have h2 := Finset.mem_Icc.1 hi
    by_cases h3 : x.jetPower ≤ δ
    · by_cases h4 : L i x = 0
      · rw [h4, hB, termMap_apply h3, termMap_apply h3, LinearMap.zero_apply, LinearMap.zero_apply]
      · rw [termMap_apply h3, termMap_apply h3, ih (j - i) (by omega) _ ?_]
        have h5 := hL.jetOrder_le i x h4
        have h6 : ∑ l, (δ - x.jetPower + x.jetOrder) l ≤ ∑ l, δ l + ∑ l, x.jetOrder l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun l _ => Nat.add_le_add_right (Nat.sub_le _ _) _
        omega
    · rw [termMap_eq_zero h3, termMap_eq_zero h3]
  obtain ⟨N, hN⟩ := hF.power j δ hδ
  obtain ⟨N', hN'⟩ := hF'.power j δ hδ
  have h2 := eq_of_firstOperator_eq_zero (f := F j δ - F' j δ) hPP hSP hPS (N := max N N')
    (fun k hk a => by
      rw [Pi.sub_apply, Pi.sub_apply, hN k (by omega), hN' k (by omega), sub_zero])
    (fun k => by
      obtain ⟨A, hA⟩ := hF.log j δ hδ k
      obtain ⟨A', hA'⟩ := hF'.log j δ hδ k
      exact ⟨max A A', fun a ha => by
        rw [Pi.sub_apply, Pi.sub_apply, hA a (by omega), hA' a (by omega), sub_zero]⟩)
    fun k a => by
      rw [firstOperator_sub, hF.equation j δ hδ, hF'.equation j δ hδ, h1, sub_self]
  funext k a
  have h3 := h2 k a
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, map_sub, h j δ hδ, sub_self,
    ite_self] at h3
  exact sub_eq_zero.1 h3

/-- The value of a solution is a solution at `t = t₀`. -/
theorem IsSeriesSolution.isValueSolution (hB : B 0 = 0) (hL : IsLevelOperator L)
    (hG : ∀ i, ∀ᶠ C : ℤ in atTop, ∀ x, L i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C) {t₀ : ℂ}
    (ht₀ : t₀ ≠ 0) {f : ℕ → ℤ → Coefficients d E} (hf : IsSeriesSolution P S B L f)
    {F : ℕ → Coefficients d E} (hF : ∀ j δ k a, F j δ k a = ∑ᶠ r, t₀ ^ r • f j r δ k a) (J : ℕ) :
    IsValueSolution P S B L t₀ J F := by
  refine ⟨fun j δ _ => hf.value hB hL hG ht₀ hF j δ, fun j δ _ => ?_, fun j δ _ k => ?_⟩
  · obtain ⟨C, hC⟩ := (hf.growth j).exists
    refine ⟨C, fun k hk a => (hF j δ k a).trans (finsum_eq_zero_of_forall_eq_zero fun r => ?_)⟩
    have := abs_nonneg r
    rw [hC _ _ k a (by omega), smul_zero]
  · obtain ⟨C, hC⟩ := (hf.growth j).exists
    obtain ⟨A, hA⟩ := ((eventually_all_finset (Finset.Icc (-(C - k)) (C - k))).2 fun r _ =>
      hf.log j r δ).exists
    refine ⟨A, fun a ha => (hF j δ k a).trans (finsum_eq_zero_of_forall_eq_zero fun r => ?_)⟩
    by_cases hr : r ∈ Finset.Icc (-(C - k)) (C - k)
    · rw [hA r hr k a ha, smul_zero]
    · rw [Finset.mem_Icc, ← abs_le, not_le] at hr
      have := abs_nonneg r
      rw [hC _ _ k a (by omega), smul_zero]

/-! ### Solutions that are series in `t` -/

theorem exists_polynomial_coeff {g : ℕ → ℂ} {M : ℕ} (hg : ∀ m > M, g m = 0) :
    ∃ p : Polynomial ℂ, ∀ m, p.coeff m = g m := by
  refine ⟨∑ m ∈ Finset.range (M + 1), Polynomial.C (g m) * Polynomial.X ^ m, fun m => ?_⟩
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (hg m (by omega)).symm

/-- The value of a polynomial whose coefficients are shifted by `N`. -/
theorem eval_eq_finsum {p : Polynomial ℂ} {N : ℕ} {g : ℤ → ℂ} (hp : ∀ m : ℕ, p.coeff m = g (m - N))
    (hg : ∀ r < -(N : ℤ), g r = 0) {t : ℂ} (ht : t ≠ 0) :
    p.eval t = t ^ N * ∑ᶠ r : ℤ, t ^ r * g r := by
  let e : ℕ ↪ ℤ := ⟨fun m => m - N, fun m m' h => by simpa using h⟩
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (p.natDegree + 1)).map e), Finset.sum_map,
    Polynomial.eval_eq_sum_range, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    change _ = t ^ N * (t ^ ((m : ℤ) - N) * g (m - N))
    rw [hp, zpow_sub₀ ht, zpow_natCast, zpow_natCast]
    field_simp
  · intro r hr
    have h1 : g r ≠ 0 := right_ne_zero_of_mul hr
    have h2 : -(N : ℤ) ≤ r := not_lt.1 fun h => h1 (hg r h)
    have h3 : (((r + N).toNat : ℕ) : ℤ) - N = r := by omega
    refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨(r + N).toNat, ?_, h3⟩)
    refine Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero ?_))
    rwa [hp, h3]

/-- **From one value of `t` to series in `t`.** For all but finitely many `t₀`, every solution at
`t = t₀` that is annihilated by `ev` for `η = 0` belongs to a solution with the same property that
is a series in `t`. The first coefficient is a polynomial in `t` with the right value at `t₀`. -/
theorem exists_series_of_value (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) (hB : B 0 = 0) (hL : IsLevelOperator L)
    (hG : ∀ i, ∀ᶠ C : ℤ in atTop, ∀ x, L i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C) {n : ℕ}
    {u : Fin n → E} {l : Fin n → E →ₗ[ℂ] ℂ} (hP : ∀ x, P x = ∑ i, l i x • u i) (ev : E →ₗ[ℂ] ℂ)
    (J : ℕ) : ∃ Z : Finset ℂ, 0 ∈ Z ∧ ∀ t₀ ∉ Z, ∀ F, IsValueSolution P S B L t₀ J F →
      (∀ j ≤ J, ∀ k a, ev (F j 0 k a) = 0) → ∃ f, IsSeriesSolution P S B L f ∧
        (∀ j ≤ J, ∀ r k a, ev (f j r 0 k a) = 0) ∧ {r | f 0 r 0 0 0 ≠ 0}.Finite ∧
        ∑ᶠ r : ℤ, t₀ ^ r • f 0 r 0 0 0 = F 0 0 0 0 ∧
        ∀ E₀ : Submodule ℂ E, (∀ x, P x ∈ E₀) → (∀ x ∈ E₀, S x ∈ E₀) →
          (∀ p, ∀ x ∈ E₀, B p x ∈ E₀) → ∀ j r δ k a, f j r δ k a ∈ E₀ := by
  classical
  -- a finite family of solutions, one for each constant
  let m : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => J
  let ι := Fin (J + 1) × Finset.Iic m × Fin n
  let c : ι → ℕ → (Fin d →₀ ℕ) → E := fun i j δ =>
    if j = i.1 ∧ δ = i.2.1 then P (u i.2.2) else 0
  choose f hf using fun i : ι => exists_family hPP hSP hPS hB hL hG (c := c i) fun j δ => by
    simp only [c]
    split_ifs
    exacts [hPP _, map_zero P]
  have hfs : ∀ i, IsSeriesSolution P S B L (f i) := fun i => IsFamily.isSeriesSolution (hf i)
  obtain ⟨N₀, hN₀, hN₀'⟩ := (((eventually_all_finset (Finset.univ : Finset ι)).2 fun i _ =>
    (eventually_all_finset (Finset.range (J + 1))).2 fun j _ => (hfs i).bddBelow j).and
      (eventually_le_atBot 0)).exists
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, N₀ = -(N : ℤ) := ⟨(-N₀).toNat, by omega⟩
  obtain ⟨C, hC⟩ := ((eventually_all_finset (Finset.univ : Finset ι)).2 fun i _ =>
    (eventually_all_finset (Finset.range (J + 1))).2 fun j _ => (hfs i).growth j).exists
  have hN : ∀ i, ∀ j ≤ J, ∀ r < -(N : ℤ), f i j r = 0 := fun i j hj =>
    hN₀ i (Finset.mem_univ i) j (Finset.mem_range.2 (by omega))
  have hC' : ∀ i, ∀ j ≤ J, ∀ r δ k a, C < k + 2 * |r| → f i j r δ k a = 0 := fun i j hj =>
    hC i (Finset.mem_univ i) j (Finset.mem_range.2 (by omega))
  -- the linear conditions are polynomials in `t`
  choose e he using fun (ω : Fin (J + 1) × ℤ × ℕ) (i : ι) =>
    exists_polynomial_coeff (g := fun q => ev (f i ω.1 (q - N) 0 ω.2.1 ω.2.2))
      (M := N + C.natAbs + ω.2.1.natAbs) fun q hq => by
        have := le_abs_self ((q : ℤ) - N)
        rw [hC' i ω.1 (by omega) _ _ _ _ (by omega), map_zero]
  obtain ⟨Z, hZ⟩ := exists_polynomial_solution e
  refine ⟨insert 0 Z, Finset.mem_insert_self _ _, fun t₀ ht F hF hev => ?_⟩
  obtain ⟨ht0, htZ⟩ : t₀ ≠ 0 ∧ t₀ ∉ Z := by simpa using ht
  let c₀ : ι → ℂ := fun i => l i.2.2 (F i.1 i.2.1 0 0)
  have hconst : ∀ j δ, j + ∑ i, δ i ≤ J → P (F j δ 0 0) = ∑ i, c₀ i • c i j δ := fun j δ hj => by
    have hδ : δ ∈ Finset.Iic m := Finset.mem_Iic.2 fun i => by
      have := Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change δ i ≤ J
      omega
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (J + 1)),
      Fintype.sum_prod_type, Finset.sum_eq_single (⟨δ, hδ⟩ : Finset.Iic m)]
    · conv_lhs => rw [← hPP, hP (F j δ 0 0), map_sum]
      simp [c, c₀]
    · intro δ' _ hδ'
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show c (⟨j, by omega⟩, δ', i) j δ = 0 from
        ite_eq_right fun h => hδ' (Subtype.ext h.2.symm), smul_zero]
    · simp
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show c (j', i) j δ = 0 from
        ite_eq_right fun h => hj' (Fin.ext h.1.symm), smul_zero]
    · simp
  -- the solution at `t₀` is a combination of the family
  let g : ℕ → ℤ → Coefficients d E := fun j r => ∑ i, c₀ i • f i j (r - 0)
  have hg : IsSeriesSolution P S B L g := IsSeriesSolution.sum hB hL Finset.univ hfs c₀ fun _ => 0
  let G : ℕ → Coefficients d E := fun j δ k a => ∑ᶠ r, t₀ ^ r • g j r δ k a
  have hG0 : ∀ j δ, P (G j δ 0 0) = ∑ i, c₀ i • c i j δ := fun j δ => by
    obtain ⟨C, hC⟩ := (hg.growth j).exists
    have h1 := (map_value (t₀ := t₀) hC (P ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.proj 0 ∘ₗ
      LinearMap.proj δ) 0 fun W hW => by simp [hW]).2
    refine h1.trans ?_
    rw [finsum_eq_single _ 0]
    · simp [g, (hf _ j).const]
    · intro r hr
      simp [g, (hf _ j).const, hr]
  have hFG : ∀ j δ, j + ∑ i, δ i ≤ J → F j δ = G j δ := hF.eq hPP hSP hPS hB hL
    (hg.isValueSolution hB hL hG ht0 (fun _ _ _ _ => rfl) J)
    fun j δ hj => (hconst j δ hj).trans (hG0 j δ).symm
  have hsol : ∀ ω, ∑ i, (e ω i).eval t₀ * c₀ i = 0 := fun ω => by
    have hω : (ω.1 : ℕ) ≤ J := by omega
    have h1 := eval_eq_finsum (p := ∑ i, e ω i * Polynomial.C (c₀ i)) (N := N)
      (g := fun r => ev (g ω.1 r 0 ω.2.1 ω.2.2)) (fun q => by simp [g, he, mul_comm])
      (fun r hr => by simp [g, hN _ _ hω r hr]) ht0
    obtain ⟨C, hC⟩ := (hg.growth ω.1).exists
    have h2 := (map_value (t₀ := t₀) hC (ev ∘ₗ LinearMap.proj ω.2.2 ∘ₗ LinearMap.proj ω.2.1 ∘ₗ
      LinearMap.proj 0) ω.2.1 fun W hW => by simp [hW]).2
    have h3 : ev (G ω.1 0 ω.2.1 ω.2.2) = 0 := by
      rw [← hFG ω.1 0 (by simpa using hω)]
      exact hev _ hω _ _
    have h4 : ∑ᶠ r : ℤ, t₀ ^ r * ev (g ω.1 r 0 ω.2.1 ω.2.2) = 0 := h2.symm.trans h3
    rw [h4, mul_zero] at h1
    simpa [Polynomial.eval_finsetSum] using h1
  obtain ⟨p, hp, hpt⟩ := hZ t₀ htZ c₀ hsol
  -- the solution that is a series in `t`
  let D := Finset.univ.sup fun i => (p i).natDegree
  have hD : ∀ i, ∀ q > D, (p i).coeff q = 0 := fun i q hq =>
    Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)).trans_lt hq)
  let s : Finset (ι × ℕ) := Finset.univ ×ˢ Finset.range (D + 1)
  let F' : ℕ → ℤ → Coefficients d E := fun j r =>
    ∑ x ∈ s, (p x.1).coeff x.2 • f x.1 j (r - (x.2 : ℤ))
  have hF' : IsSeriesSolution P S B L F' := IsSeriesSolution.sum hB hL s
    (fun x : ι × ℕ => hfs x.1) (fun x => (p x.1).coeff x.2) fun x => x.2
  have hf0 : ∀ i r, f i 0 r 0 0 0 = if r = 0 then c i 0 0 else 0 := fun i r => by
    rw [(hfs i).leading hPP hSP hPS, ite_eq_left ⟨rfl, rfl⟩, (hf i 0).const]
  have hF'0 : ∀ r, F' 0 r 0 0 0 = ∑ x ∈ s, if r = x.2 then (p x.1).coeff x.2 • c x.1 0 0 else 0 :=
    fun r => by
      simp only [F', Finset.sum_apply, Pi.smul_apply, hf0, smul_ite, smul_zero, sub_eq_zero]
  refine ⟨F', hF', fun j hj r k a => ?_, ?_, ?_, fun E₀ hE hE' hE'' j r δ k a => ?_⟩
  · -- the coefficient of `t^{r + N}` in the polynomial identity
    have hj' : j < J + 1 := by omega
    have h1 : ev (F' j r 0 k a) = ∑ i, ∑ q ∈ Finset.range (D + 1),
        (p i).coeff q * ev (f i j (r - q) 0 k a) := by
      simp only [F', Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul, s,
        Finset.sum_product]
    rw [h1]
    by_cases hr : r < -(N : ℤ)
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q _ => ?_
      rw [hN i j hj _ (by omega)]
      simp
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, r = M - N := ⟨(r + N).toNat, by omega⟩
      have h2 := congrArg (fun P : Polynomial ℂ => P.coeff M) (hp (⟨j, hj'⟩, k, a))
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun q q' => (p i).coeff q * (e (⟨j, hj'⟩, k, a) i).coeff q']
      trans ∑ q ∈ Finset.range (D + M + 1), (p i).coeff q * ev (f i j (r - q) 0 k a)
      · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun q _ hq => ?_
        rw [hD i q (by simpa using hq), zero_mul]
      · symm
        rw [Finset.sum_congr rfl fun q hq => ?_]
        · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun q _ hq => ?_
          have hq' : M < q := by simpa using hq
          rw [hN i j hj _ (by omega)]
          simp
        · have hq' : q ≤ M := by simpa [Nat.lt_succ_iff] using hq
          rw [he, Nat.cast_sub hq', show (M : ℤ) - q - N = r - q by omega]
  · refine (Finset.finite_toSet ((Finset.range (D + 1)).image fun q : ℕ => (q : ℤ))).subset
      fun r hr => by_contra fun h => hr ?_
    rw [hF'0]
    refine Finset.sum_eq_zero fun x hx => ite_eq_right fun h1 => h ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x.2, (Finset.mem_product.1 hx).2, h1.symm⟩)
  · have h1 : F 0 0 0 0 = ∑ i, c₀ i • c i 0 0 := by
      rw [hFG 0 0 (by simp)]
      change ∑ᶠ r, t₀ ^ r • g 0 r 0 0 0 = _
      rw [finsum_eq_single _ 0]
      · simp [g, hf0]
      · intro r hr
        simp [g, hf0, hr]
    rw [h1, finsum_eq_sum_of_support_subset
      (s := (Finset.range (D + 1)).image fun q : ℕ => (q : ℤ))]
    · simp only [hF'0, Finset.smul_sum]
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hpt i, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))), Finset.sum_smul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_eq_single (q : ℤ)]
      · simp [smul_smul, mul_comm]
      · intro r _ hr
        rw [ite_eq_right hr, smul_zero]
      · exact fun h => absurd (Finset.mem_image_of_mem _ hq) h
    · intro r hr
      by_contra h
      refine hr ?_
      beta_reduce
      rw [hF'0, Finset.sum_eq_zero fun x hx => ite_eq_right fun h1 => h ?_, smul_zero]
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x.2, (Finset.mem_product.1 hx).2, h1.symm⟩)
  · simp only [F', Finset.sum_apply, Pi.smul_apply]
    refine E₀.sum_mem fun x _ => E₀.smul_mem _ ((hf x.1 j).mem E₀ (fun x _ => hE x) hE' hE''
      (fun j δ => ?_) _ _ _ _)
    simp only [c]
    split_ifs
    exacts [hE _, E₀.zero_mem]

end MolecularGround
