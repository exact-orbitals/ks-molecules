module
public import MolecularGround.Analysis.PairInnerLimit
public import MolecularGround.Analysis.SingleFromSeries

/-!
# The equation of the inner series

The polynomials in the logarithm to which a solution in the ratio is close at ratio zero give a
series in `|x|` at fixed `X`. This series solves the equations of the single tag at `x`, order by
order: first at unit vectors, and then at all vectors by a change of scale.
-/

open Filter Topology MeasureTheory Polynomial Set
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

/-! ### The operator of a tag on the terms of a series -/

section Operator

variable {mol : Molecule} {k q : ℕ} {S : Set (Config k)} {γ : Config k → ℝ}

/-- The operator acts on a finite sum term by term. -/
lemma tagOperator_sum_mul {ι : Type*} [Fintype ι] (D : ℝ) (p : ℕ) (y : Fin q → R3)
    {f : ι → Config k → ℂ} (c : ι → ℂ) (hS : IsOpen S) {X : Config k} (hX : X ∈ S)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) S) : mol.tagOperator D p y (fun Y => ∑ j, f j Y * c j) X =
      ∑ j, mol.tagOperator D p y (f j) X * c j := by
  simp only [tagOperator_eq_differential,
    tagDifferential_sum_mul D p c hS hX fun j _ => hf j, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_mul_assoc]

lemma seriesTerm_sum_mul {ι : Type*} [Fintype ι] (j : ℤ) (l : ℝ) (β : ι → ℝ → Config k → ℂ)
    (c : ι → ℂ) : seriesTerm γ j (fun l Y => ∑ i, β i l Y * c i) l =
      fun Y => ∑ i, seriesTerm γ j (β i) l Y * c i := by
  funext Y
  simp only [seriesTerm, Finset.smul_sum, smul_mul_assoc]

lemma IsConeExponent.contDiffOn_seriesTerm (hγ : IsConeExponent S γ) (j : ℤ) (l : ℝ)
    {β : ℝ → Config k → ℂ} (hβ : ContDiffOn ℝ ∞ (fun Y => β (l + Real.log ‖Y‖) Y) S) :
    ContDiffOn ℝ ∞ (seriesTerm γ j β l) S :=
  ((Real.contDiff_exp.comp_contDiffOn (seriesLogAmplitude_smooth hγ j l)).smul hβ).congr
    fun Y hY => by
    rw [seriesTerm, ← seriesLogAmplitude_exp _ _ (hγ.cone.ne_zero Y hY)]
    rfl

/-- The operator of order at least two on a finite sum, at a unit vector. -/
lemma tagOperator_geTwo_seriesTerm_sum {ι : Type*} [Fintype ι] (D : ℝ) {p : ℕ} (hp : 2 ≤ p)
    (y : Fin q → R3) (hγ : IsConeExponent S γ) (j : ℤ) (l : ℝ) {β : ι → ℝ → Config k → ℂ}
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun Y => β i (l + Real.log ‖Y‖) Y) S) (c : ι → ℂ) {X : Config k}
    (hX : X ∈ S) (hX' : ‖X‖ = 1) :
    mol.tagOperator D p y (seriesTerm γ j (fun l Y => ∑ i, β i l Y * c i) l) X =
      Real.exp (-(l * γ X)) • ∑ i, normalizedHigherTag mol p y γ j l (β i) X * c i := by
  rw [seriesTerm_sum_mul, tagOperator_sum_mul D p y c hγ.cone.isOpen hX
    fun i => hγ.contDiffOn_seriesTerm j l (hβ i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_mul_assoc]
  congr 1
  exact (inv_smul_eq_iff₀ (Real.exp_pos _).ne').1
    (tagOperator_geTwo_seriesTerm_unit mol D p hp y hγ j l (β i) hX hX' (hβ i))

lemma multipole_smul (h : ℕ) {x : R3} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) (z : R3) :
    multipole h (c • x) z = (c ^ (h + 1))⁻¹ * multipole h x z := by
  obtain ⟨ν, _, f, p, hf, -, he⟩ := exists_split_multipole h
  have h1 (j : ν) : f j (c • x) = (c ^ (h + 1))⁻¹ * f j x := by
    have h2 := (hf j).2 (Real.log c) x hx
    rw [Real.exp_log hc, smul_eq_mul, mul_comm (-_), ← Real.rpow_def_of_pos hc,
      Real.rpow_neg hc.le] at h2
    exact_mod_cast h2
  rw [he _ _ (smul_ne_zero hc.ne' hx), he _ _ hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h1, mul_assoc]

lemma tagMultipole_smul (hS : IsDirectionCone S) (h : ℕ) (y : Fin q → R3) {X : Config k}
    (hX : X ∈ S) {c : ℝ} (hc : 0 < c) :
    mol.tagMultipole h (c • X) y = (c ^ (h + 1))⁻¹ * mol.tagMultipole h X y := by
  have h1 (i : Fin k) (z : R3) : multipole h (pos (c • X) i) z =
      (c ^ (h + 1))⁻¹ * multipole h (pos X i) z := by
    rw [pos_smul, multipole_smul h ((hS.separated X hX).1 i) hc]
  have h2 (i j : Fin k) : (if i < j then 1 / dist (pos (c • X) i) (pos (c • X) j) else 0) =
      c⁻¹ * if i < j then 1 / dist (pos X i) (pos X j) else 0 := by
    split_ifs
    · rw [pos_smul, pos_smul, dist_smul₀, Real.norm_of_nonneg hc.le, one_div, mul_inv, one_div]
    · rw [mul_zero]
  simp only [Molecule.tagMultipole, h1, h2, mul_left_comm _ (c ^ (h + 1))⁻¹, ← Finset.mul_sum,
    ← mul_sub, mul_add]
  congr 1
  split_ifs with h0
  · simp [h0]
  · simp

/-- The operator of order `p` has the degree `-p`. -/
lemma tagOperator_comp_smul (hS : IsDirectionCone S) (D : ℝ) {p : ℕ} (hp : p ≠ 0) (y : Fin q → R3)
    {X : Config k} (hX : X ∈ S) {c : ℝ} (hc : 0 < c) {f : Config k → ℂ}
    (hf : ContDiffAt ℝ ∞ f (c • X)) : mol.tagOperator D p y (fun Y => f (c • Y)) X =
      (c ^ p : ℝ) • mol.tagOperator D p y f (c • X) := by
  have hc' := hc.ne'
  have h1 : mol.tagMultipole (p - 1) X y = c ^ p * mol.tagMultipole (p - 1) (c • X) y := by
    rw [tagMultipole_smul hS _ y hX hc, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hp),
      mul_inv_cancel_left₀ (pow_ne_zero _ hc')]
  have h2 (g : Config k → ℂ) (i : Fin k × Fin 3) : partialDeriv i (fun Y => g (c • Y)) =
      fun Y => c • partialDeriv i g (c • Y) := by
    funext Y
    rw [partialDeriv, fderiv_comp_smul, smul_apply, partialDeriv]
  have h3 : Δ (fun Y => f (c • Y)) X = (c ^ 2 : ℝ) • Δ f (c • X) := by
    rw [laplacian_eq_sum_partialDeriv_at (f := fun Y => f (c • Y))
      (hf.comp X (contDiffAt_id.const_smul c)),
      laplacian_eq_sum_partialDeriv_at hf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : partialDeriv i (fun Y => c • partialDeriv i f (c • Y)) X =
        c • partialDeriv i (fun Y => partialDeriv i f (c • Y)) X := by
      exact congrArg (· (EuclideanSpace.single i 1)) (congrFun
        (fderiv_const_smul_field (𝕜 := ℝ) c (f := fun Y => partialDeriv i f (c • Y))) X)
    rw [h2, h4, h2, smul_smul, sq]
  have h5 : fderiv ℝ (fun Y => f (c • Y)) X X = fderiv ℝ f (c • X) (c • X) := by
    rw [fderiv_comp_smul, smul_apply, map_smul]
  have h6 : ‖c • X‖ = c * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  simp only [Molecule.tagOperator, h1, h3, h5, h6, smul_sub, smul_add]
  congr 1
  · congr 1
    · rw [smul_smul]
    · split_ifs with h
      · subst h
        simp only [pow_one, smul_add, smul_smul]
        congr 2 <;> field_simp
      · simp
  · split_ifs with h
    · subst h
      rw [smul_comm]
    · simp

end Operator

/-! ### The equation at unit vectors -/

section Equation

variable {m : ℕ} {mol : Molecule} {D d e q : ℝ} {r : ℕ} {V : Set (Config m × Config 1)}
  {K : ℕ → ℕ} {w : ∀ i, Fin (K i) → R3 → ℂ}
  {F : ∀ i, Fin (K i) → (Config m × Config 1) × ℝ → ℝ → ℂ}

/-- The coefficient of order `i` at ratio zero. It is a function of `l = log |x|`, and `τ` is the
value of the free logarithm. -/
def innerCoefficient {n : ℕ} (w : Fin n → R3 → ℂ)
    (F : Fin n → (Config m × Config 1) × ℝ → ℝ → ℂ) (τ l : ℝ) (X : Config m × Config 1)
    (y : R3) : ℂ :=
  ∑ j, (logLimit fun t => F j (X, t) τ).eval ((l - τ : ℝ) : ℂ) * w j y

lemma innerCoefficient_smul {n : ℕ} {w : Fin n → R3 → ℂ}
    {F : Fin n → (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hF : ∀ j, ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ρ τ, F j ((s • a.1, t • a.2), ρ) τ = F j (a, ρ) τ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : Config m × Config 1) (τ l : ℝ) (y : R3) :
    innerCoefficient w F τ l (s • a.1, t • a.2) y = innerCoefficient w F τ l a y := by
  simp only [innerCoefficient, hF _ s t hs ht]

lemma isDirectionCone_fst (hV : IsOpen V) (hne : V.Nonempty)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V)
    (hsep : ∀ a ∈ V, IsSeparated a.1) : IsDirectionCone (Prod.fst '' V) where
  isOpen := isOpenMap_fst _ hV
  nonempty := hne.image _
  smul_mem := by
    rintro t ht _ ⟨a, ha, rfl⟩
    exact ⟨_, hs t 1 ht one_pos a ha, rfl⟩
  separated := by
    rintro _ ⟨a, ha, rfl⟩
    exact hsep a ha

lemma isOpenCone_slice (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V) (X : Config m) :
    IsOpenCone {Y : Config 1 | (X, Y) ∈ V} where
  isOpen := hV.preimage (Continuous.prodMk_right X)
  smul_mem t ht Y hY := by simpa using hs 1 t one_pos ht _ hY
  ne_zero Y hY := (hV' hY).2.1

lemma isConeExponent_slice (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V) (X : Config m) :
    IsConeExponent {Y : Config 1 | (X, Y) ∈ V} (tagExponent mol 1 d) := by
  have h1 := isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl
  have h2 := isOpenCone_slice hV hV' hs X
  exact ⟨h2, h1.smooth.mono h2.ne_zero, fun l X hX => h1.degree l X (h2.ne_zero X hX)⟩

lemma IsPairAdmissiblePolynomial.contDiffOn_logLimit_slice {T : ℝ}
    {f : (Config m × Config 1) × ℝ → ℝ → ℂ} (hf : IsPairAdmissiblePolynomial V T f 0) (hT : 0 < T)
    (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m) (X : Config m) (τ l : ℝ) : ContDiffOn ℝ ∞
      (fun Y => (logLimit fun t => f ((X, Y), t) τ).eval ((l + Real.log ‖Y‖ - τ : ℝ) : ℂ))
      {Y : Config 1 | (X, Y) ∈ V} := fun Y hY => by
  have h0 : Y ≠ 0 := (hV' hY).2.1
  have h1 := hf.contDiffAt_logLimit hV hT (a := (X, Y)) hY τ (L := fun b => l + Real.log ‖b.2‖ - τ)
    ((contDiffAt_const.add ((contDiffAt_snd.norm ℝ h0).log (norm_ne_zero_iff.2 h0))).sub
      contDiffAt_const)
  exact (h1.comp Y (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- A term of the series is smooth in `x`. -/
lemma contDiffOn_innerTerm {T : ℝ} (hT : 0 < T) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V) {n : ℕ} (w : Fin n → R3 → ℂ)
    {F : Fin n → (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hF : ∀ j, IsPairAdmissiblePolynomial V T (F j) 0) (X : Config m) (τ l : ℝ) (y : R3) (p : ℤ) :
    ContDiffOn ℝ ∞ (seriesTerm (tagExponent mol 1 d) p
      (fun l x => innerCoefficient w F τ l (X, x) y) l) {Y : Config 1 | (X, Y) ∈ V} :=
  (isConeExponent_slice hV hV' hs X).contDiffOn_seriesTerm p l (.sum fun j _ =>
    ((hF j).contDiffOn_logLimit_slice hT hV hV' X τ l).mul contDiffOn_const)

/-- **The equation at unit vectors.** -/
theorem IsPairSolution.inner_equation_unit (h : IsPairSolution mol D d e r V w F) (hD : 0 < D)
    (hd : 0 < d) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V)
    (hsep : ∀ a ∈ V, IsSeparated a.1) (hq : 0 < q) (hw : ∀ i j, HasWeight q (w i j))
    (hF : ∀ i j, IsPairAdmissiblePolynomial V (d / D) (F i j) 0)
    (hFs : ∀ i j, ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ρ τ,
      F i j ((s • a.1, t • a.2), ρ) τ = F i j (a, ρ) τ) {a : Config m × Config 1} (ha : a ∈ V)
    (ha1 : ‖a.1‖ = 1) (ha2 : ‖a.2‖ = 1) (τ l : ℝ) {η : R3 → ℝ} (hη : IsTest η) (J : ℕ) :
    ∫ y, ((mol.oneElectron η y - e * η y) • seriesTerm (tagExponent mol 1 d) (-J)
        (fun l x => innerCoefficient (w J) (F J) τ l (a.1, x) y) l a.2 +
      η y • ∑ i ∈ Finset.range J, mol.tagOperator d (J - i) (fun _ : Fin 1 => y)
        (seriesTerm (tagExponent mol 1 d) (-i)
          (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) l) a.2) = 0 := by
  have hT := div_pos hd hD
  let S : Set (Config 1) := {Y | (a.1, Y) ∈ V}
  let γ : Config 1 → ℝ := tagExponent mol 1 d
  let Λ (i : ℕ) (j : Fin (K i)) (Y : Config 1) : ℂ[X] := logLimit fun t => F i j ((a.1, Y), t) τ
  have hγ : IsConeExponent S γ := isConeExponent_slice hV hV' hs a.1
  have hψ := hη.oneElectron_memLp mol e
  have hval (i : ℕ) : HasSpanLimit (fun t y => ∑ j, F i j (a, t) τ * w i j y)
      fun L y => ∑ j, (Λ i j a.2).eval (L : ℂ) * w i j y :=
    .sum fun j => .of_mul ((hw i j).mono hq.le |>.memLp le_rfl)
      ((hF i j).hasLogLimit hT ha (l := fun _ => τ) (.const _))
  let A : ℝ := Real.exp (-(l * γ a.2))
  -- the operator of order one
  have hone (i : ℕ) (y : R3) : mol.tagOperator d 1 (fun _ : Fin 1 => y)
      (seriesTerm γ (-i) (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) l) a.2 =
        A • ∑ j, (C (d : ℂ) * (derivative (Λ i j a.2) - C (i : ℂ) * Λ i j a.2)).eval
          ((l - τ : ℝ) : ℂ) * w i j y := by
    have h2 := (contDiffOn_innerTerm (mol := mol) (d := d) hT hV hV' hs (w i) (hF i) a.1 τ l y
      (-i)).contDiffAt (hγ.cone.isOpen.mem_nhds ha)
    have h3 (P : ℂ[X]) : HasDerivAt (fun l : ℝ => P.eval ((l - τ : ℝ) : ℂ))
        ((derivative P).eval ((l - τ : ℝ) : ℂ)) l := by
      have h4 : HasDerivAt (fun l : ℝ => ((l - τ : ℝ) : ℂ)) 1 l := by
        exact_mod_cast ((hasDerivAt_id l).sub_const τ).ofReal_comp
      exact ((P.hasDerivAt ((l - τ : ℝ) : ℂ)).comp l h4).congr_deriv (mul_one _)
    have h4 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h3 (Λ i j a.2)).mul_const (w i j y)
    have h5 := tagOperator_one_seriesTerm (mol := mol) hd.ne' isDirectionCone_single le_rfl
      (b := fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) (p := -i) (l := l)
      (hV' ha).2.1 (by exact_mod_cast h2.differentiableAt (by simp)) ?_
      (by rw [ha2, Real.log_one, add_zero]; exact h4) (fun _ : Fin 1 => y)
    · refine (Eq.trans (by norm_cast) h5).trans ?_
      simp only [ha2, Real.one_rpow, mul_one, Real.log_one, add_zero, div_one, innerCoefficient,
        mul_comm d, mul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A, γ, Λ, Complex.real_smul, eval_mul, eval_sub, eval_C]
      push_cast
      ring
    · exact fun t ht => by
        simpa only [one_smul] using innerCoefficient_smul (hFs i) one_pos ht a τ _ y
  -- the operators of higher order
  have hgeTwo (p i : ℕ) (hp : 2 ≤ p) (y : R3) : mol.tagOperator d p (fun _ : Fin 1 => y)
      (seriesTerm γ (-i) (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) l) a.2 =
        A • ∑ j, normalizedHigherTag mol p (fun _ : Fin 1 => y) γ (-i) (l - τ + τ)
          (fun r Y => (Λ i j Y).eval ((r - τ : ℝ) : ℂ)) a.2 * w i j y := by
    rw [sub_add_cancel]
    have h1 := tagOperator_geTwo_seriesTerm_sum (mol := mol) d hp (fun _ : Fin 1 => y) hγ (-i) l
      (β := fun j r Y => (Λ i j Y).eval ((r - τ : ℝ) : ℂ))
      (fun j => (hF i j).contDiffOn_logLimit_slice hT hV hV' a.1 τ l) (w i · y) ha ha2
    exact_mod_cast h1
  have hterm (i : ℕ) (y : R3) :
      seriesTerm γ (-i) (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) l a.2 =
        A • ∑ j, (Λ i j a.2).eval ((l - τ : ℝ) : ℂ) * w i j y := by
    simp only [seriesTerm, ha2, Real.one_rpow, mul_one, Real.log_one, add_zero]
    rfl
  -- the source
  obtain ⟨H, H₀, hH, hH₀, he⟩ : ∃ H H₀, HasSpanLimit H H₀ ∧
      (∀ y, ∑ i ∈ Finset.range J, mol.tagOperator d (J - i) (fun _ : Fin 1 => y)
        (seriesTerm γ (-i) (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) l) a.2 =
          A • H₀ (l - τ) y) ∧ ∀ᶠ t in 𝓝[>] 0, ∫ y, ((mol.oneElectron η y - e * η y) •
            ∑ j, F J j (a, t) τ * w J j y + η y • H t y) = 0 := by
    cases J with
    | zero =>
      refine ⟨_, _, .zero, by simp, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      simpa using h.level η hη a ha t ht τ
    | succ i =>
      have hC := isDirectionCone_fst hV ⟨a, ha⟩ hs hsep
      refine ⟨_, _, ((HasSpanLimit.sum fun j => .of_mul ((hw i j).mono hq.le |>.memLp le_rfl)
        ((hF i j).pairTransport_hasLogLimit hV hV' hD hd ha r i τ)).add (.sum_mem
          (s := Finset.range i) fun k hk => .sum fun j => (hF k j).hasSpanLimit_pairInnerTag hV hV'
            hD hd ha ha2 hq (hw k j) mol (h := i + 1 - k) (by grind) (-k) τ)).add (.sum_mem
              (s := Finset.range i) fun n hn => (IsPairSpan.sum fun j => isPairSpan_pairOuterTag
                (mol := mol) hC hD hd hV hV' (fun b hb => ⟨b, hb, rfl⟩) (hF (i - 1 - n) j)
                  (hw (i - 1 - n) j) (h := n + 2) (by omega) (-r)).hasSpanLimit_pow hq hT ha τ
                    (n := n + 2) (by omega)), fun y => ?_, ?_⟩
      · rw [Finset.sum_range_succ, add_comm, Nat.add_sub_cancel_left, hone, Finset.sum_const_zero,
          add_zero, smul_add]
        exact congrArg _ ((Finset.sum_congr rfl fun k hk => hgeTwo (i + 1 - k) k
          (by have := Finset.mem_range.1 hk; omega) y).trans Finset.smul_sum.symm)
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        exact h.equation i η hη a ha ha1 ha2 t ht τ
  have h2 := (hval J).integral_eq_zero hH hψ hη.memLp he (l - τ)
  have h3 (y : R3) : (mol.oneElectron η y - e * η y) • seriesTerm γ (-J)
        (fun l x => innerCoefficient (w J) (F J) τ l (a.1, x) y) l a.2 +
      η y • ∑ i ∈ Finset.range J, mol.tagOperator d (J - i) (fun _ : Fin 1 => y)
        (seriesTerm γ (-i) (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) l) a.2 =
      A • ((mol.oneElectron η y - e * η y) • ∑ j, (Λ J j a.2).eval ((l - τ : ℝ) : ℂ) * w J j y +
        η y • H₀ (l - τ) y) := by
    rw [hterm, hH₀, smul_add, smul_comm A, smul_comm A]
  exact (integral_congr_ae (.of_forall h3)).trans (by rw [integral_smul, h2, smul_zero])

/-- **The equation at all vectors.** -/
theorem IsPairSolution.inner_equation (h : IsPairSolution mol D d e r V w F) (hD : 0 < D)
    (hd : 0 < d) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V)
    (hsep : ∀ a ∈ V, IsSeparated a.1) (hq : 0 < q) (hw : ∀ i j, HasWeight q (w i j))
    (hF : ∀ i j, IsPairAdmissiblePolynomial V (d / D) (F i j) 0)
    (hFs : ∀ i j, ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ρ τ,
      F i j ((s • a.1, t • a.2), ρ) τ = F i j (a, ρ) τ) {X : Config m × Config 1} (hX : X ∈ V)
    (τ l : ℝ) {η : R3 → ℝ} (hη : IsTest η) (J : ℕ) :
    ∫ y, ((mol.oneElectron η y - e * η y) • seriesTerm (tagExponent mol 1 d) (-J)
        (fun l x => innerCoefficient (w J) (F J) τ l (X.1, x) y) l X.2 +
      η y • ∑ i ∈ Finset.range J, mol.tagOperator d (J - i) (fun _ : Fin 1 => y)
        (seriesTerm (tagExponent mol 1 d) (-i)
          (fun l x => innerCoefficient (w i) (F i) τ l (X.1, x) y) l) X.2) = 0 := by
  have hT := div_pos hd hD
  have hγ := isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl
  have hX1 : 0 < ‖X.1‖ := norm_pos_iff.2 (hV' hX).1
  let c : ℝ := ‖X.2‖
  have hc : 0 < c := norm_pos_iff.2 (hV' hX).2.1
  let a : Config m × Config 1 := (‖X.1‖⁻¹ • X.1, c⁻¹ • X.2)
  have ha : a ∈ V := hs _ _ (inv_pos.2 hX1) (inv_pos.2 hc) X hX
  have ha1 : ‖a.1‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hX1.ne']
  have ha2 : ‖a.2‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne']
  have hX2 : X.2 = c • a.2 := by rw [smul_inv_smul₀ hc.ne']
  -- a term at `X`, as a term at the unit vector
  have hterm (i : ℕ) (y : R3) {Y : Config 1} (hY : Y ≠ 0) :
      seriesTerm (tagExponent mol 1 d) (-i)
        (fun l x => innerCoefficient (w i) (F i) τ l (X.1, x) y) l (c • Y) =
      ((c ^ i)⁻¹ : ℝ) • seriesTerm (tagExponent mol 1 d) (-i)
        (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) (l + Real.log c) Y := by
    have h1 : tagExponent mol 1 d (c • Y) = tagExponent mol 1 d Y := by
      simpa [Real.exp_log hc] using hγ.degree (Real.log c) Y hY
    have h2 : innerCoefficient (w i) (F i) τ (l + Real.log ‖c • Y‖) (X.1, c • Y) y =
        innerCoefficient (w i) (F i) τ (l + Real.log c + Real.log ‖Y‖) (a.1, Y) y := by
      have h3 := innerCoefficient_smul (w := w i) (hFs i) hX1 hc (a.1, Y) τ
        (l + Real.log ‖c • Y‖) y
      rw [smul_inv_smul₀ hX1.ne'] at h3
      rw [h3, norm_smul, Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_ne_zero_iff.2 hY),
        add_assoc]
    simp only [seriesTerm, h1, h2, smul_smul]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _),
      Real.rpow_sub hc, Real.rpow_intCast, zpow_neg, zpow_natCast, Real.rpow_def_of_pos hc,
      add_mul, neg_add, Real.exp_add, Real.exp_neg (Real.log c * _)]
    ring
  have hop (i : ℕ) (hi : i < J) (y : R3) : mol.tagOperator d (J - i) (fun _ : Fin 1 => y)
      (seriesTerm (tagExponent mol 1 d) (-i)
        (fun l x => innerCoefficient (w i) (F i) τ l (X.1, x) y) l) X.2 =
      ((c ^ J)⁻¹ : ℝ) • mol.tagOperator d (J - i) (fun _ : Fin 1 => y)
        (seriesTerm (tagExponent mol 1 d) (-i)
          (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) (l + Real.log c)) a.2 := by
    have h1 := (contDiffOn_innerTerm (mol := mol) (d := d) hT hV hV' hs (w i) (hF i) X.1 τ l y
      (-i)).contDiffAt ((isOpenCone_slice hV hV' hs X.1).isOpen.mem_nhds hX)
    have h2 := tagOperator_comp_smul (mol := mol) isDirectionCone_single d (p := J - i) (by omega)
      (fun _ : Fin 1 => y) (hV' ha).2.1 hc (hX2 ▸ h1)
    have h3 := (tagOperator_congr (mol := mol) (D := d) (p := J - i) (y := fun _ : Fin 1 => y)
      (Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds (hV' ha).2.1)
        fun Y hY => hterm i y hY)).symm.trans h2
    have h4 := tagOperator_const_smul (mol := mol) (D := d) (J - i) (fun _ : Fin 1 => y)
      (inv_ne_zero (pow_ne_zero i hc.ne')) (seriesTerm (tagExponent mol 1 d) (-i)
        (fun l x => innerCoefficient (w i) (F i) τ l (a.1, x) y) (l + Real.log c)) a.2
    have h5 := h4.symm.trans h3
    rw [← hX2] at h5
    rw [← inv_smul_eq_iff₀ (pow_ne_zero _ hc.ne'), smul_smul, ← mul_inv, ← pow_add,
      Nat.sub_add_cancel hi.le] at h5
    exact h5.symm
  have h1 := h.inner_equation_unit hD hd hV hV' hs hsep hq hw hF hFs ha ha1 ha2 τ (l + Real.log c)
    hη J
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans ((integral_smul ((c ^ J)⁻¹ : ℝ) _).trans
    (by rw [h1, smul_zero]))
  have h2 := hterm J y (hV' ha).2.1
  rw [← hX2] at h2
  simp only [h2, Finset.sum_congr rfl fun i hi => hop i (Finset.mem_range.1 hi) y, smul_add,
    Finset.smul_sum, smul_comm ((c ^ J)⁻¹ : ℝ)]

end Equation

end MolecularGround
