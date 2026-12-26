module

public import MolecularGround.Analysis.SolutionFamilies
public import MolecularGround.Analysis.OuterPhaseDerivative
public import MolecularGround.Analysis.CartesianLogCoefficient

/-!
# A single solution from a double series

Let `m` tags leave at `X` and one more tag at `x`, and let one electron stay at `y`. The part of the
lowest order in `1/|X|` of the double series of these tags is a series in `x`. Its coefficients are
polynomials in the logarithms of `|X|` and `|x|` and in the number `λ`.

If the first coefficient is not zero, this series gives a single solution: a number `a - λ` takes
the place of `log |X|`. Then the first coefficient does not depend on `λ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {m k q : ℕ} {D d e : ℝ}

/-! ### The inner series -/

/-- The part of lowest order in `1/|X|` of a double series in `|X|` and `|x|`, for `m` tags at `X`
of rate `D` and one tag at `x` of rate `d`. The coefficient `B i a l λ (X, x)` depends on
`a = log |X|`, on `l = log |x|`, on `λ`, on the directions of `X` and `x`, and on `y`. For fixed `X`
and every `a` the series in `x` solves the equation of a single tag order by order. -/
structure IsInnerSeries (mol : Molecule) {m : ℕ} (D d e : ℝ) (𝒲 : Set (Config m × Config 1))
    (k : Config m → ℝ) (B : ℕ → ℝ → ℝ → ℝ → Config m × Config 1 → R3 → ℂ) : Prop where
  /-- Each coefficient is a finite sum of monomials in `a`, `l` and `λ`. Their factors are smooth in
  the directions of `X` and `x` and are functions of `y` in `H²` with an exponential weight. -/
  finite : ∀ i, ∃ w > 0, ∃ (ι : Type) (_ : Fintype ι) (u : ι → R3 → ℂ) (p q r : ι → ℕ)
    (c : ι → Config m × Config 1 → ℂ),
    (∀ j, Continuous (u j) ∧ IsWeightedH2 w (u j)) ∧
    (∀ j, ContDiffOn ℝ ∞ (c j) 𝒲 ∧
      ∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ 𝒲, c j (s • X.1, t • X.2) = c j X) ∧
    ∀ a l lam : ℝ, ∀ X ∈ 𝒲, ∀ y,
      B i a l lam X y = ∑ j, ((a ^ p j * l ^ q j * lam ^ r j : ℝ) • c j X) * u j y
  /-- The first coefficient depends only on `a + λ`, on the directions and on `y`. -/
  leading : ∀ a l lam : ℝ, ∀ X ∈ 𝒲, B 0 a l lam X = B 0 (a + lam) 0 0 X
  /-- All coefficients vanish when the electron that stays is at the origin. -/
  zero : ∀ i a l lam, ∀ X ∈ 𝒲, B i a l lam X 0 = 0
  /-- The equation of the single tag, order by order, with the phase `outerPhase D d X - k X`. -/
  equation : ∀ (J : ℕ) (a l lam : ℝ) (η : R3 → ℝ), IsTest η → ∀ X ∈ 𝒲,
    let term (i : ℕ) (y : R3) : Config 1 → ℂ :=
      seriesTerm (tagExponent mol 1 d) (-i) (fun l x =>
        Real.exp (lam * (outerPhase D d X.1 x - k X.1)) • B i a l lam (X.1, x) y) l
    ∫ y, ((mol.oneElectron η y - e * η y) • term J y X.2 +
      η y • ∑ i ∈ Finset.range J,
        mol.tagOperator d (J - i) (fun _ : Fin 1 => y) (term i y) X.2) = 0

/-! ### The phase and the set of directions -/

/-- The phase of the single tag is smooth in all directions at once. -/
lemma contDiffAt_outerPhase_pair {n : WithTop ℕ∞} {X : Config m × Config 1} (h1 : X.1 ≠ 0)
    (h2 : X.2 ≠ 0) (h : ∀ i, (D / ‖X.1‖) • pos X.1 i ≠ (d / ‖X.2‖) • pos X.2 0) :
    ContDiffAt ℝ n (fun X : Config m × Config 1 => outerPhase D d X.1 X.2) X := by
  refine ContDiffAt.sum fun i _ => ?_
  have h3 : ContDiffAt ℝ n (fun X : Config m × Config 1 => (D / ‖X.1‖) • pos X.1 i) X :=
    (contDiffAt_const.div (contDiffAt_fst.norm ℝ h1) (norm_ne_zero_iff.2 h1)).smul
      ((posL i).contDiff.contDiffAt.comp X contDiffAt_fst)
  have h4 : ContDiffAt ℝ n (fun X : Config m × Config 1 => (d / ‖X.2‖) • pos X.2 0) X :=
    (contDiffAt_const.div (contDiffAt_snd.norm ℝ h2) (norm_ne_zero_iff.2 h2)).smul
      ((posL 0).contDiff.contDiffAt.comp X contDiffAt_snd)
  have h5 := sub_ne_zero.2 (h i)
  exact contDiffAt_const.div ((h3.sub h4).norm ℝ h5) (norm_ne_zero_iff.2 h5)

/-- The gradient of the phase in `x` is continuous in all directions at once. -/
lemma continuousAt_fderiv_outerPhase {X : Config m × Config 1} (h1 : X.1 ≠ 0)
    (h2 : X.2 ≠ 0) (h : ∀ i, (D / ‖X.1‖) • pos X.1 i ≠ (d / ‖X.2‖) • pos X.2 0) :
    ContinuousAt (fun X : Config m × Config 1 => fderiv ℝ (outerPhase D d X.1) X.2) X := by
  let f := fun X : Config m × Config 1 => outerPhase D d X.1 X.2
  have h3 : ContDiffAt ℝ 1 f (X.1, X.2) := contDiffAt_outerPhase_pair h1 h2 h
  have h4 : ContDiffAt ℝ 1 (fun p : (Config m × Config 1) × Config 1 => (p.1.1, p.2)) (X, X.2) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have h5 : ContDiffAt ℝ 1 (Function.uncurry fun (X : Config m × Config 1) (x : Config 1) =>
      f (X.1, x)) (X, X.2) := h3.comp (X, X.2) h4
  exact (ContDiffAt.fderiv (m := 0) h5 contDiffAt_snd (by norm_num)).continuousAt

/-- The phase does not depend on the lengths of `X` and `x`. -/
lemma outerPhase_smul_smul (D d : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (Y : Config m)
    (x : Config 1) : outerPhase D d (s • Y) (t • x) = outerPhase D d Y x := by
  rw [outerPhase_smul D d _ ht]
  have h1 : ∀ i, (D / ‖s • Y‖) • pos (s • Y) i = (D / ‖Y‖) • pos Y i := fun i => by
    rw [norm_smul, Real.norm_of_nonneg hs.le, pos_smul, smul_smul]
    congr 1
    field_simp
  simp only [outerPhase, h1]

lemma fderiv_outerPhase_smul_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (Y : Config m)
    (x : Config 1) :
    t • fderiv ℝ (outerPhase D d (s • Y)) (t • x) = fderiv ℝ (outerPhase D d Y) x := by
  have h1 : (fun x => outerPhase D d (s • Y) (t • x)) = outerPhase D d Y :=
    funext fun x => outerPhase_smul_smul D d hs ht Y x
  rw [← h1, fderiv_comp_smul]

/-- A smaller set of directions, on which a given function is not zero and the phase has no critical
point. -/
lemma exists_noncritical_subset (hm : 1 ≤ m) (hD : 0 < D) (hd : 0 < d)
    {𝒲 : Set (Config m × Config 1)} (h𝒲 : IsOpen 𝒲)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ 𝒲, (s • X.1, t • X.2) ∈ 𝒲)
    (hsep : ∀ X ∈ 𝒲, IsSeparated X.1 ∧ IsSeparated X.2 ∧
      ∀ i, (D / ‖X.1‖) • pos X.1 i ≠ (d / ‖X.2‖) • pos X.2 0)
    {g : Config m × Config 1 → ℂ} (hg : ContinuousOn g 𝒲)
    (hgs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ 𝒲, g (s • X.1, t • X.2) = g X)
    (hne : ∃ X ∈ 𝒲, g X ≠ 0) :
    ∃ 𝒲' ⊆ 𝒲, IsOpen 𝒲' ∧ 𝒲'.Nonempty ∧
      (∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ 𝒲', (s • X.1, t • X.2) ∈ 𝒲') ∧
      ∀ X ∈ 𝒲', g X ≠ 0 ∧ fderiv ℝ (outerPhase D d X.1) X.2 ≠ 0 := by
  have h0 : ∀ X ∈ 𝒲, X.1 ≠ 0 ∧ X.2 ≠ 0 ∧
      ∀ i, (D / ‖X.1‖) • pos X.1 i ≠ (d / ‖X.2‖) • pos X.2 0 := fun X hX =>
    ⟨fun h => (hsep X hX).1.1 ⟨0, hm⟩ (by simp [h, pos_zero]),
      config_one_ne_zero (hsep X hX).2.1, (hsep X hX).2.2⟩
  have h1 : IsOpen (𝒲 ∩ g ⁻¹' {0}ᶜ) := hg.isOpen_inter_preimage h𝒲 isOpen_compl_singleton
  obtain ⟨X, hX, hXg⟩ := hne
  obtain ⟨Y, hY, hYf⟩ := exists_outerPhase_noncritical hm hD hd h1 ⟨X, hX, hXg⟩
    fun X hX => h0 X hX.1
  have h2 : ContinuousOn (fun X : Config m × Config 1 => fderiv ℝ (outerPhase D d X.1) X.2)
      (𝒲 ∩ g ⁻¹' {0}ᶜ) := fun X hX =>
    have h3 := h0 X hX.1
    (continuousAt_fderiv_outerPhase h3.1 h3.2.1 h3.2.2).continuousWithinAt
  refine ⟨𝒲 ∩ g ⁻¹' {0}ᶜ ∩ (fun X => fderiv ℝ (outerPhase D d X.1) X.2) ⁻¹' {0}ᶜ,
    fun X hX => hX.1.1, h2.isOpen_inter_preimage h1 isOpen_compl_singleton,
    ⟨Y, hY, hYf⟩, fun s t h3 h4 X hX => ⟨⟨hs s t h3 h4 X hX.1.1, ?_⟩, ?_⟩,
    fun X hX => ⟨hX.1.2, hX.2⟩⟩
  · simpa [hgs s t h3 h4 X hX.1.1] using hX.1.2
  · intro (h5 : fderiv ℝ (outerPhase D d (s • X.1)) (t • X.2) = 0)
    refine hX.2 (?_ : fderiv ℝ (outerPhase D d X.1) X.2 = 0)
    rw [← fderiv_outerPhase_smul_smul h3 h4, h5, smul_zero]

/-! ### Polynomials in the logarithms -/

/-- A finite sum of monomials in `l` and `λ` in the form that `IsFormalSolution` asks for. -/
lemma exists_polynomial_form {𝒞 : Set (Config k)} {f : ℝ → ℝ → Config k → R3 → ℂ} {w : ℝ}
    (hw : 0 < w) {ι : Type} [Fintype ι] {u : ι → R3 → ℂ} {p q : ι → ℕ} {c : ι → Config k → ℂ}
    (hu : ∀ j, Continuous (u j) ∧ IsWeightedH2 w (u j))
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) 𝒞 ∧ ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, c j (t • X) = c j X)
    (hf : ∀ l lam : ℝ, ∀ X ∈ 𝒞, ∀ y,
      f l lam X y = ∑ j, ((l ^ p j * lam ^ q j : ℝ) • c j X) * u j y) :
    ∃ w > 0, ∃ (N : ℕ) (u : Fin N → R3 → ℂ) (c : Fin N → Fin N → Fin N → Config k → ℂ),
      (∀ j, Continuous (u j) ∧ IsWeightedH2 w (u j)) ∧
      (∀ j p q, ContDiffOn ℝ ∞ (c j p q) 𝒞 ∧
        ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, c j p q (t • X) = c j p q X) ∧
      ∀ (l lam : ℝ), ∀ X ∈ 𝒞, ∀ y,
        f l lam X y = ∑ j, ∑ p : Fin N, ∑ q : Fin N,
          ((l ^ (p : ℕ) * lam ^ (q : ℕ) : ℝ) • c j p q X) * u j y := by
  classical
  let e := (Fintype.equivFin ι).symm
  let M := Fintype.card ι
  let K := ∑ j, (p j + q j) + 1
  have hpq : ∀ j, p j < M + K ∧ q j < M + K := fun j => by
    have h1 := Finset.single_le_sum (f := fun j => p j + q j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    simp only [K]
    omega
  refine ⟨w, hw, M + K, Fin.append (fun j => u (e j)) 0,
    Fin.append (fun j P Q => if (P : ℕ) = p (e j) ∧ (Q : ℕ) = q (e j) then c (e j) else 0) 0,
    fun j => ?_, fun j P Q => ?_, fun l lam X hX y => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hu (e j)
    · simpa using ⟨continuous_const, isWeightedH2_zero⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      split_ifs
      · exact hc (e j)
      · exact ⟨contDiffOn_const, fun _ _ _ _ => rfl⟩
    · simp only [Fin.append_right]
      exact ⟨contDiffOn_const, fun _ _ _ _ => rfl⟩
  · rw [hf l lam X hX y, Fin.sum_univ_add, ← e.sum_comp]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single ⟨p (e j), (hpq _).1⟩, Finset.sum_eq_single ⟨q (e j), (hpq _).2⟩]
    · simp
    · intro Q _ hQ
      simp [Fin.ext_iff.not.1 hQ]
    · simp
    · intro P _ hP
      simp [Fin.ext_iff.not.1 hP]
    · simp

/-- With `a - λ` in place of `a`, a sum of monomials in `a`, `l` and `λ` is a sum of monomials in
`l` and `λ`. -/
lemma sum_monomials_sub {ι : Type} [Fintype ι] (p q r : ι → ℕ) (c v : ι → ℂ) (a l lam : ℝ) :
    ∑ j, (((a - lam) ^ p j * l ^ q j * lam ^ r j : ℝ) • c j) * v j =
      ∑ s : (j : ι) × Fin (p j + 1), ((l ^ q s.1 * lam ^ (s.2 + r s.1) : ℝ) •
        (((-1) ^ (s.2 : ℕ) * a ^ (p s.1 - s.2) * (p s.1).choose s.2 : ℝ) • c s.1)) * v s.1 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_neg_add, add_pow, ← Fin.sum_univ_eq_sum_range
    (fun s => (-lam) ^ s * a ^ (p j - s) * ((p j).choose s : ℝ)), Finset.sum_mul, Finset.sum_mul,
    Finset.sum_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, neg_pow, pow_add]
  congr 2
  ring

/-! ### The equation -/

/-- The operators of the tags commute with a constant factor. -/
lemma tagOperator_const_smul (p : ℕ) (y : Fin q → R3) {c : ℝ} (hc : c ≠ 0) (f : Config k → ℂ)
    (X : Config k) : mol.tagOperator D p y (c • f) X = c • mol.tagOperator D p y f X := by
  have h1 : Δ (c • f) X = c • Δ f X := congrFun (InnerProductSpace.laplacian_CLE_comp_left
    (f := f) (l := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))) X
  simp only [Molecule.tagOperator, h1, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
  split_ifs <;> module

lemma seriesTerm_const_smul (γ : Config k → ℝ) (p : ℤ) (c : ℝ) (b : ℝ → Config k → ℂ) (l : ℝ) :
    seriesTerm γ p (fun l X => c • b l X) l = c • seriesTerm γ p b l := by
  funext X
  simp only [seriesTerm, Pi.smul_apply]
  exact smul_comm _ _ _

/-- The formal equation remains true if all terms are multiplied by one constant. -/
lemma formal_equation_const_smul {c : ℝ} (hc : c ≠ 0) {η : R3 → ℝ} {J : ℕ} {X : Config k}
    {term : ℕ → R3 → Config k → ℂ}
    (h : ∫ y, ((mol.oneElectron η y - e * η y) • term J y X + η y • ∑ i ∈ Finset.range J,
      mol.tagOperator d (J - i) (fun _ : Fin 1 => y) (term i y) X) = 0) :
    ∫ y, ((mol.oneElectron η y - e * η y) • (c • term J y) X + η y • ∑ i ∈ Finset.range J,
      mol.tagOperator d (J - i) (fun _ : Fin 1 => y) (c • term i y) X) = 0 := by
  rw [← smul_zero c, ← h, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [tagOperator_const_smul _ _ hc, Pi.smul_apply, ← Finset.smul_sum]
  module

/-! ### The single solution -/

namespace IsInnerSeries

variable {𝒲 : Set (Config m × Config 1)} {κ : Config m → ℝ}
  {B : ℕ → ℝ → ℝ → ℝ → Config m × Config 1 → R3 → ℂ}

/-- A value of the first coefficient that is not zero is a bound state. -/
lemma isBoundState (h : IsInnerSeries mol D d e 𝒲 κ B) {a : ℝ} {X : Config m × Config 1}
    (hX : X ∈ 𝒲) (hx : X.2 ≠ 0) (hne : B 0 a 0 0 X ≠ 0) : IsBoundState mol e (B 0 a 0 0 X) := by
  obtain ⟨w, -, ι, _, u, p, q, r, c, hu, -, hB⟩ := h.finite 0
  have h1 : B 0 a 0 0 X = fun y => ∑ j, ((a ^ p j * 0 ^ q j * 0 ^ r j : ℝ) • c j X) * u j y :=
    funext (hB a 0 0 X hX)
  refine ⟨hne, ?_, ?_, fun η hη => ?_⟩
  · rw [h1]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hu j).1
  · rw [h1]
    refine memLp_finsetSum _ fun j _ => MemLp.const_mul ?_ _
    obtain ⟨-, g, l, h2, -⟩ := (hu j).2
    exact h2.hasH1Gradient.memLp
  · let C := Real.exp (-(0 * tagExponent mol 1 d X.2)) *
      ‖X.2‖ ^ ((-((0 : ℕ) : ℤ) : ℤ) - tagExponent mol 1 d X.2)
    have hC : C ≠ 0 :=
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)).ne'
    have h2 : ∀ y, seriesTerm (tagExponent mol 1 d) (-((0 : ℕ) : ℤ)) (fun l x =>
        Real.exp (0 * (outerPhase D d X.1 x - κ X.1)) • B 0 a l 0 (X.1, x) y) 0 X.2 =
          C • B 0 a 0 0 X y := fun y => by
      simp only [seriesTerm, zero_mul, Real.exp_zero, one_smul, C]
      rw [h.leading a _ 0 (X.1, X.2) hX, add_zero]
    have h3 := h.equation 0 a 0 0 η hη X hX
    simp only [h2, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero, smul_comm _ C,
      integral_smul] at h3
    exact (smul_eq_zero.1 h3).resolve_left hC

/-- For fixed `X` and with `a - λ` in place of `log |X|`, the inner series is a formal solution of
the tag at `x`. -/
lemma isFormalSolution (h : IsInnerSeries mol D d e 𝒲 κ B) {𝒲' : Set (Config m × Config 1)}
    (h𝒲 : 𝒲' ⊆ 𝒲) {a : ℝ} (hx : ∀ X ∈ 𝒲', X.2 ≠ 0) (hne : ∀ X ∈ 𝒲', B 0 a 0 0 X ≠ 0)
    (X : Config m) : IsFormalSolution mol d e {x | (X, x) ∈ 𝒲'} (outerPhase D d X)
      fun i l lam x => B i (a - lam) l lam (X, x) where
  finite i := by
    obtain ⟨w, hw, ι, _, u, p, q, r, c, hu, hc, hB⟩ := h.finite i
    refine exists_polynomial_form (ι := (j : ι) × Fin (p j + 1)) hw (u := fun s => u s.1)
      (p := fun s => q s.1) (q := fun s => s.2 + r s.1)
      (c := fun s x => ((-1) ^ (s.2 : ℕ) * a ^ (p s.1 - s.2) * (p s.1).choose s.2 : ℝ) •
        c s.1 (X, x)) (fun s => hu s.1) (fun s => ⟨?_, fun t ht x hx => ?_⟩)
      fun l lam x hx y => ?_
    · exact ((hc s.1).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x hx => h𝒲 hx).const_smul _
    · have h1 := (hc s.1).2 1 t one_pos ht (X, x) (h𝒲 hx)
      rw [one_smul] at h1
      simp only [h1]
    · rw [hB _ _ _ _ (h𝒲 hx), sum_monomials_sub]
  leading x hx' := by
    have h1 : ∀ l lam, B 0 (a - lam) l lam (X, x) = B 0 a 0 0 (X, x) := fun l lam => by
      rw [h.leading _ l lam _ (h𝒲 hx'), sub_add_cancel]
    simp only [h1]
    exact ⟨h.isBoundState (h𝒲 hx') (hx _ hx') (hne _ hx'), fun _ _ => trivial⟩
  zero i l lam x hx := h.zero i _ l lam _ (h𝒲 hx)
  equation J l lam η hη x hx := by
    have h0 := h.equation J (a - lam) l lam η hη _ (h𝒲 hx)
    dsimp only at h0
    have h1 := formal_equation_const_smul (Real.exp_pos (lam * κ X)).ne' (term := fun i y =>
      seriesTerm (tagExponent mol 1 d) (-i) (fun l x =>
        Real.exp (lam * (outerPhase D d X x - κ X)) • B i (a - lam) l lam (X, x) y) l) h0
    have h2 : ∀ x, lam * κ X + lam * (outerPhase D d X x - κ X) = lam * outerPhase D d X x :=
      fun x => by ring
    simpa only [← seriesTerm_const_smul, smul_smul, ← Real.exp_add, h2] using h1

/-- **A single solution from the inner series.** -/
theorem hasSingleSolution (h : IsInnerSeries mol D d e 𝒲 κ B) (hm : 1 ≤ m) (hD : 0 < D)
    (hd : 0 < d) (h𝒲 : IsOpen 𝒲)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ 𝒲, (s • X.1, t • X.2) ∈ 𝒲)
    (hsep : ∀ X ∈ 𝒲, IsSeparated X.1 ∧ IsSeparated X.2 ∧
      ∀ i, (D / ‖X.1‖) • pos X.1 i ≠ (d / ‖X.2‖) • pos X.2 0)
    (hne : ∃ a, ∃ X ∈ 𝒲, B 0 a 0 0 X ≠ 0) : HasSingleSolution mol e := by
  obtain ⟨a, X, hX, hXa⟩ := hne
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hXa
  obtain ⟨w, -, ι, _, u, p, q, r, c, -, hc, hB⟩ := h.finite 0
  have hcont : ContinuousOn (fun X => ∑ j, ((a ^ p j * 0 ^ q j * 0 ^ r j : ℝ) • c j X) * u j y) 𝒲 :=
    continuousOn_finsetSum _ fun j _ =>
      ((hc j).1.continuousOn.fun_const_smul _).mul continuousOn_const
  obtain ⟨𝒲', h1, h2, h3, h4, h5⟩ := exists_noncritical_subset (g := fun X => B 0 a 0 0 X y)
    hm hD hd h𝒲 hs hsep (hcont.congr fun X hX => hB a 0 0 X hX y)
    (fun s t hs' ht X hX => by
      simp only [hB _ _ _ _ hX, hB _ _ _ _ (hs s t hs' ht X hX), (hc _).2 s t hs' ht X hX])
    ⟨X, hX, hy⟩
  exact ⟨m, D, d, 𝒲', hm, hD, hd, h2, h3, h4,
    fun X hX => ⟨(hsep X (h1 hX)).1, (hsep X (h1 hX)).2.1, (hsep X (h1 hX)).2.2, (h5 X hX).2⟩,
    fun X _ => ⟨_, h.isFormalSolution h1 (fun Y hY => config_one_ne_zero (hsep Y (h1 hY)).2.1)
      (fun Y hY h6 => (h5 Y hY).1 (congrFun h6 y)) X.1⟩⟩

end IsInnerSeries

end MolecularGround
