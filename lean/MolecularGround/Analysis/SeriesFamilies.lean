module

public import MolecularGround.Analysis.LevelOperators
public import MolecularGround.Analysis.SeriesEquation

/-!
# Solving the equation of the series order by order

The equation `f_j - P f_j + (P + S) (∂f_j/∂s + ∑ L_i f_{j-i}) = 0`, with `1 ≤ i ≤ j`, is solved step
by step in `j`. The constants in the range of `P` are free (`exists_family`).
-/

open Filter

@[expose] public noncomputable section

namespace MolecularGround

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {P S : E →ₗ[ℂ] E} {d : ℕ}

/-! ### The solution as a function of the right side -/

theorem firstOperator_sub (f f' : ℤ → ℕ → E) (k : ℤ) (a : ℕ) :
    firstOperator P S (f - f') k a = firstOperator P S f k a - firstOperator P S f' k a := by
  have h : seriesDeriv 0 (f - f') k a = seriesDeriv 0 f k a - seriesDeriv 0 f' k a := by
    simp only [seriesDeriv_zero_apply, Pi.sub_apply]
    module
  simp only [firstOperator, h, Pi.sub_apply, map_sub]
  module

/-- What is known about the solution `f` of the first equation with the right side `g`, which ends
at `N` in `k` and at `A` in `a`. -/
structure IsFirstSolution (P S : E →ₗ[ℂ] E) (g : ℤ → ℕ → E) (v : E) (N : ℤ) (A : ℕ)
    (f : ℤ → ℕ → E) : Prop where
  equation : ∀ k a, firstOperator P S f k a = g k a
  const : P (f 0 0) = v
  power : ∀ k > N + 2, ∀ a, f k a = 0
  log : ∀ k, ∀ a ≥ A + 1, f k a = 0
  mem : ∀ E₀ : Submodule ℂ E, (∀ x ∈ E₀, P x ∈ E₀) → (∀ x ∈ E₀, S x ∈ E₀) → v ∈ E₀ →
    (∀ k a, g k a ∈ E₀) → ∀ k a, f k a ∈ E₀

theorem exists_solver (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) : ∃ G : (ℤ → ℕ → E) → E → ℤ → ℕ → E, ∀ g v (N : ℤ) (A : ℕ),
      (∀ k > N, ∀ a, g k a = 0) → (∀ k, ∀ a ≥ A, g k a = 0) → P v = v → v = 0 ∨ -2 ≤ N →
        IsFirstSolution P S g v N A (G g v) := by
  classical
  let R : (ℤ → ℕ → E) → E → ℤ → ℕ → Prop := fun g v N A =>
    (∀ k > N, ∀ a, g k a = 0) ∧ (∀ k, ∀ a ≥ A, g k a = 0) ∧ P v = v ∧ (v = 0 ∨ -2 ≤ N)
  have hex : ∀ g v N A, R g v N A → ∃ f, IsFirstSolution P S g v N A f := fun g v N A h => by
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_firstOperator_eq hPP hSP hPS h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨f, h1, h2, h3, h4, h5⟩
  have huniq : ∀ g v N A N' A' f f', IsFirstSolution P S g v N A f →
      IsFirstSolution P S g v N' A' f' → f = f' := fun g v N A N' A' f f' h h' => by
    have h1 := eq_of_firstOperator_eq_zero (f := f - f') hPP hSP hPS (N := max N N' + 2)
      (fun k hk a => by
        rw [Pi.sub_apply, Pi.sub_apply, h.power k (by omega), h'.power k (by omega), sub_zero])
      (fun k => ⟨max A A' + 1, fun a ha => by
        rw [Pi.sub_apply, Pi.sub_apply, h.log k a (by omega), h'.log k a (by omega), sub_zero]⟩)
      fun k a => by rw [firstOperator_sub, h.equation, h'.equation, sub_self]
    funext k a
    have h2 := h1 k a
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, map_sub, h.const, h'.const,
      sub_self, ite_self] at h2
    exact sub_eq_zero.1 h2
  refine ⟨fun g v => if h : ∃ N A, R g v N A then (hex g v _ _ h.choose_spec.choose_spec).choose
    else 0, fun g v N A h1 h2 h3 h4 => ?_⟩
  have h : ∃ N A, R g v N A := ⟨N, A, h1, h2, h3, h4⟩
  obtain ⟨f, hf⟩ := hex g v N A ⟨h1, h2, h3, h4⟩
  beta_reduce
  rw [dite_eq_left h, ← huniq _ _ _ _ _ _ _ _ hf
    (hex g v _ _ h.choose_spec.choose_spec).choose_spec]
  exact hf

/-! ### The operators -/

/-- The coefficients of a series in `η`, `s` and `log s`. -/
abbrev Coefficients (d : ℕ) (E : Type*) := (Fin d →₀ ℕ) → ℤ → ℕ → E

/-- The derivative `∂/∂s`. -/
def seriesD : (ℤ → ℕ → E) →ₗ[ℂ] ℤ → ℕ → E where
  toFun := seriesDeriv 0
  map_add' f g := by
    funext k a
    simp only [seriesDeriv_zero_apply, Pi.add_apply]
    module
  map_smul' c f := by
    funext k a
    simp only [seriesDeriv_zero_apply, Pi.smul_apply, RingHom.id_apply]
    module

/-- The derivatives take values in the same subspaces, if these grow downwards in `k` and `a`. -/
theorem seriesD_pow_mem {f : ℤ → ℕ → E} {Z : ℤ → ℕ → Submodule ℂ E}
    (hZ : ∀ k a, Z (k + 2) a ≤ Z k a ∧ Z (k + 2) (a + 1) ≤ Z k a) (h : ∀ k a, f k a ∈ Z k a)
    (n : ℕ) : ∀ k a, (seriesD ^ n) f k a ∈ Z k a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k a
    rw [pow_succ', mul_apply_eq_comp]
    change seriesDeriv 0 _ k a ∈ Z k a
    rw [seriesDeriv_zero_apply]
    exact (Z k a).add_mem ((Z k a).smul_mem _ ((hZ k a).1 (ih _ _)))
      ((Z k a).smul_mem _ ((hZ k a).2 (ih _ _)))

theorem seriesD_pow_eq_zero {f : ℤ → ℕ → E} {N : ℤ} (h : ∀ k > N, ∀ a, f k a = 0) (n : ℕ) :
    ∀ k > N, ∀ a, (seriesD ^ n) f k a = 0 := fun k hk a => by
  have h1 := seriesD_pow_mem (f := f) (Z := fun k _ => if N < k then ⊥ else ⊤) (fun k a => by
    by_cases h : N < k
    · simp [h, show N < k + 2 by omega]
    · simp [h]) (fun k a => by
      by_cases h' : N < k
      · simp [h', h k h']
      · simp [h']) n k a
  rw [ite_eq_left hk] at h1
  exact (Submodule.mem_bot _).1 h1

theorem seriesD_pow_eq_zero_log {f : ℤ → ℕ → E} {A : ℕ} (h : ∀ k, ∀ a ≥ A, f k a = 0) (n : ℕ) :
    ∀ k, ∀ a ≥ A, (seriesD ^ n) f k a = 0 := fun k a ha => by
  have h1 := seriesD_pow_mem (f := f) (Z := fun _ a => if A ≤ a then ⊥ else ⊤) (fun k a => by
    by_cases h : A ≤ a
    · simp [h, show A ≤ a + 1 by omega]
    · simp [h]) (fun k a => by
      by_cases h' : A ≤ a
      · simp [h', h k a h']
      · simp [h']) n k a
  rw [ite_eq_left ha] at h1
  exact (Submodule.mem_bot _).1 h1

open Classical in
/-- The operator `B η^κ s^{p/2} (∂/∂s)^q (∂/∂η)^ν` on the coefficients of a series, where `B` is a
linear map of the values. -/
def termMap (x : OperatorExponents d) (B : E →ₗ[ℂ] E) :
    Coefficients d E →ₗ[ℂ] Coefficients d E where
  toFun W δ k a := if x.jetPower ≤ δ then
    jetFactor δ x • B ((seriesD ^ x.sOrder) (W (δ - x.jetPower + x.jetOrder)) (k - x.sPower) a)
    else 0
  map_add' W W' := by
    funext δ k a
    simp only [Pi.add_apply, map_add, smul_add]
    split_ifs <;> simp
  map_smul' c W := by
    funext δ k a
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs
    · rw [smul_comm]
    · rw [smul_zero]

theorem termMap_apply {x : OperatorExponents d} {B : E →ₗ[ℂ] E} {W : Coefficients d E}
    {δ : Fin d →₀ ℕ} (h : x.jetPower ≤ δ) (k : ℤ) (a : ℕ) : termMap x B W δ k a =
      jetFactor δ x • B ((seriesD ^ x.sOrder) (W (δ - x.jetPower + x.jetOrder)) (k - x.sPower) a) :=
  ite_eq_left h

theorem termMap_eq_zero {x : OperatorExponents d} {B : E →ₗ[ℂ] E} {W : Coefficients d E}
    {δ : Fin d →₀ ℕ} (h : ¬ x.jetPower ≤ δ) (k : ℤ) (a : ℕ) : termMap x B W δ k a = 0 :=
  ite_eq_right h

/-- The terms `∑ L_i f_{j-i}` of the equation. -/
def seriesSource (B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E) (L : ℕ → LevelOperator d)
    (f : ℕ → ℤ → Coefficients d E) (j : ℕ) (r : ℤ) (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) : E :=
  ∑ i ∈ Finset.Icc 1 j, ∑ᶠ x, termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a

/-- A solution of the equation for all `j`, `r` and `δ`, with the constants `c` at `t⁰`. -/
structure IsFamily (P S : E →ₗ[ℂ] E) (B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E)
    (L : ℕ → LevelOperator d) (c : ℕ → (Fin d →₀ ℕ) → E) (f : ℕ → ℤ → Coefficients d E) (j : ℕ) :
    Prop where
  equation : ∀ r δ k a, firstOperator P S (f j r δ) k a =
    -(P (seriesSource B L f j r δ k a) + S (seriesSource B L f j r δ k a))
  const : ∀ r δ, P (f j r δ 0 0) = if r = 0 then c j δ else 0
  bddBelow : ∀ᶠ N : ℤ in atBot, ∀ r < N, f j r = 0
  growth : ∀ᶠ C : ℤ in atTop, ∀ r δ k a, C < k + 2 * |r| → f j r δ k a = 0
  log : ∀ r δ, ∀ᶠ A : ℕ in atTop, ∀ k, ∀ a ≥ A, f j r δ k a = 0
  mem : ∀ E₀ : Submodule ℂ E, (∀ x ∈ E₀, P x ∈ E₀) → (∀ x ∈ E₀, S x ∈ E₀) →
    (∀ p, ∀ x ∈ E₀, B p x ∈ E₀) → (∀ j δ, c j δ ∈ E₀) → ∀ r δ k a, f j r δ k a ∈ E₀

theorem exists_family (hPP : ∀ x, P (P x) = P x) (hSP : ∀ x, S (P x) = 0)
    (hPS : ∀ x, P (S x) = 0) {B : MvPolynomial (Fin 3) ℂ → E →ₗ[ℂ] E} (hB : B 0 = 0)
    {L : ℕ → LevelOperator d} (hL : IsLevelOperator L)
    (hG : ∀ i, ∀ᶠ C : ℤ in atTop, ∀ x, L i x ≠ 0 → x.sPower + 2 * |x.tPower| ≤ C)
    {c : ℕ → (Fin d →₀ ℕ) → E} (hc : ∀ j δ, P (c j δ) = c j δ) :
    ∃ f, ∀ j, IsFamily P S B L c f j := by
  obtain ⟨G, hG'⟩ := exists_solver hPP hSP hPS
  let Q : (j : ℕ) → ((b : ℕ) → b < j → ℤ → Coefficients d E) → ℤ → Coefficients d E :=
    fun j w r δ => G (fun k a => -(P (seriesSource B L (fun b => if h : b < j then w b h else 0)
      j r δ k a) + S (seriesSource B L (fun b => if h : b < j then w b h else 0) j r δ k a)))
      (if r = 0 then c j δ else 0)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ → Coefficients d E, ∀ j, f j = Q j fun b _ => f b :=
    ⟨wellFounded_lt.fix Q, fun m => wellFounded_lt.fix_eq Q m⟩
  have hf' : ∀ j r δ, f j r δ = G (fun k a => -(P (seriesSource B L f j r δ k a) +
      S (seriesSource B L f j r δ k a))) (if r = 0 then c j δ else 0) := fun j r δ => by
    have h1 : seriesSource B L (fun b => if h : b < j then f b else 0) j =
        seriesSource B L f j := by
      funext r δ k a
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := Finset.mem_Icc.1 hi
      simp [show j - i < j by omega]
    conv_lhs => rw [hf]
    simp only [Q, h1]
  refine ⟨f, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hsub : ∀ i ∈ Finset.Icc 1 j, j - i < j := fun i hi => by
    have := Finset.mem_Icc.1 hi
    omega
  -- bounds that hold for all earlier series and all operators
  obtain ⟨N, hN⟩ := ((eventually_all_finset (Finset.Icc 1 j)).2 fun i hi =>
    (ih _ (hsub i hi)).bddBelow).exists
  obtain ⟨N', hN'⟩ : ∃ N' : ℤ, ∀ i ∈ Finset.Icc 1 j, ∀ x, L i x ≠ 0 → N' ≤ x.tPower :=
    ((eventually_all_finset (l := atBot) (Finset.Icc 1 j)).2 fun i _ => by
      obtain ⟨N, hN⟩ := hL.bddBelow i
      exact eventually_atBot.2 ⟨N, fun M hM x hx => hM.trans (hN x hx)⟩).exists
  obtain ⟨C, hC⟩ := ((eventually_all_finset (Finset.Icc 1 j)).2 fun i hi =>
    (ih _ (hsub i hi)).growth).exists
  obtain ⟨C', hC', hC0⟩ := (((eventually_all_finset (Finset.Icc 1 j)).2 fun i _ => hG i).and
    (eventually_ge_atTop (-C))).exists
  have hterm : ∀ i ∈ Finset.Icc 1 j, ∀ r δ k a, ∀ x,
      termMap x (B (L i x)) (f (j - i) (r - x.tPower)) δ k a ≠ 0 →
        L i x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower ∧ k + 2 * |r| ≤ C + C' := by
    intro i hi r δ k a x hx
    have h1 : x.jetPower ≤ δ := by_contra fun h => hx (termMap_eq_zero h k a)
    have h2 : L i x ≠ 0 := fun h => hx (by
      rw [termMap_apply h1, h, hB, LinearMap.zero_apply, smul_zero])
    refine ⟨h2, h1, by_contra fun h => hx ?_, by_contra fun h => hx ?_⟩
    · rw [hN i hi _ (not_le.1 h), map_zero]
      rfl
    · have h3 := hC' i hi x h2
      have h4 := abs_add_le (r - x.tPower) x.tPower
      rw [sub_add_cancel] at h4
      rw [termMap_apply h1, seriesD_pow_eq_zero (N := C - 2 * |r - x.tPower|)
        (fun k hk a => hC i hi _ _ k a (by omega)) _ _ (by omega), map_zero, smul_zero]
  have hsrc0 : ∀ r δ k a, (r < N + N' ∨ C + C' < k + 2 * |r|) → seriesSource B L f j r δ k a = 0 :=
    fun r δ k a h => Finset.sum_eq_zero fun i hi => finsum_eq_zero_of_forall_eq_zero fun x => by
      by_contra hx
      obtain ⟨h1, h2, h3, h4⟩ := hterm i hi r δ k a x hx
      have := hN' i hi x h1
      omega
  have hsrcA : ∀ r δ, ∀ᶠ A : ℕ in atTop, ∀ k, ∀ a ≥ A, seriesSource B L f j r δ k a = 0 := by
    intro r δ
    choose T hT using fun i => exists_terms hL N i r δ
    have h1 := (eventually_all_finset (Finset.Icc 1 j)).2 fun i hi =>
      (eventually_all_finset (T i)).2 fun x _ =>
        (ih _ (hsub i hi)).log (r - x.tPower) (δ - x.jetPower + x.jetOrder)
    filter_upwards [h1] with A hA k a ha
    refine Finset.sum_eq_zero fun i hi => finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_contra hx
    obtain ⟨h1, h2, h3, -⟩ := hterm i hi r δ k a x hx
    refine hx ?_
    rw [termMap_apply h2, seriesD_pow_eq_zero_log (hA i hi x ((hT i x).2 ⟨h1, h2, h3⟩)) _ _ _ ha,
      map_zero, smul_zero]
  have hsol : ∀ r δ, ∃ A, IsFirstSolution P S (fun k a => -(P (seriesSource B L f j r δ k a) +
      S (seriesSource B L f j r δ k a))) (if r = 0 then c j δ else 0) (C + C' - 2 * |r|) A
      (f j r δ) := fun r δ => by
    obtain ⟨A, hA⟩ := (hsrcA r δ).exists
    refine ⟨A, ?_⟩
    conv => arg 7; rw [hf']
    refine hG' _ _ _ _ (fun k hk a => ?_) (fun k a ha => ?_) ?_ ?_
    · rw [hsrc0 r δ k a (Or.inr (by omega))]
      simp
    · rw [hA k a ha]
      simp
    · split_ifs
      · exact hc j δ
      · exact map_zero P
    · split_ifs with h
      · right
        rw [h]
        simp
        omega
      · exact Or.inl rfl
  choose A hA using hsol
  refine ⟨fun r δ => (hA r δ).equation, fun r δ => (hA r δ).const, ?_, ?_, fun r δ => ?_,
    fun E₀ hP hS hB' hc' r δ => (hA r δ).mem E₀ hP hS ?_ fun k a => ?_⟩
  · refine eventually_atBot.2 ⟨min 0 (N + N'), fun M hM r hr => ?_⟩
    funext δ k a
    have h := (hA r δ).mem ⊥ (fun x hx => by simp [(Submodule.mem_bot ℂ).1 hx])
      (fun x hx => by simp [(Submodule.mem_bot ℂ).1 hx])
      (by rw [ite_eq_right (by omega)]; exact Submodule.zero_mem _)
      (fun k a => by rw [hsrc0 r δ k a (Or.inl (by omega))]; simp) k a
    exact (Submodule.mem_bot _).1 h
  · exact eventually_atTop.2 ⟨C + C' + 2, fun M hM r δ k a h => (hA r δ).power k (by omega) a⟩
  · exact eventually_atTop.2 ⟨A r δ + 1, fun M hM k a ha => (hA r δ).log k a (hM.trans ha)⟩
  · split_ifs
    exacts [hc' j δ, E₀.zero_mem]
  · have h : seriesSource B L f j r δ k a ∈ E₀ := by
      refine Submodule.sum_mem _ fun i hi => ?_
      refine finsum_induction (· ∈ E₀) E₀.zero_mem (fun _ _ => E₀.add_mem) fun x => ?_
      by_cases h : x.jetPower ≤ δ
      · rw [termMap_apply h]
        exact E₀.smul_mem _ (hB' _ _ (seriesD_pow_mem (Z := fun _ _ => E₀)
          (fun _ _ => ⟨le_rfl, le_rfl⟩) ((ih _ (hsub i hi)).mem E₀ hP hS hB' hc' _ _) _ _ _))
      · rw [termMap_eq_zero h]
        exact E₀.zero_mem
    exact E₀.neg_mem (E₀.add_mem (hP _ h) (hS _ h))

end MolecularGround
