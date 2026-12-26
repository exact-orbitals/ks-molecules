module

public import MolecularGround.Analysis.ConeBarrierEstimate
public import MolecularGround.Analysis.SmoothSymbols
public import MolecularGround.Analysis.TurnEstimate

/-!
# An estimate with a polynomial loss for difference quotients

A family `W s` is bounded near a direction with the exponent `D` and the polynomial loss `A` if
`e^{D|X|} |X|^{-A} W s` is bounded in `L²` near the direction, uniformly for small `s`. For a family
in `H²` with every smaller exponent and a weight in `y`, this holds with the loss `A + 1` if it
holds for `(H_n - E) W` with the loss `A` (`IsSharp.of_shifted`). The same is true for any number of
difference quotients along a rotation, with the same loss (`HasBounds.of_shifted`): the difference
quotient of the Coulomb energy is of the order `1/|X|`, which pays for the loss of one power.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- A power is bounded by an exponential function. -/
lemma exists_rpow_le_exp (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ r : ℝ, 1 ≤ r → r ^ p ≤ M * Real.exp (δ * r) := by
  obtain ⟨N, hN⟩ := exists_nat_ge p
  refine ⟨N.factorial / δ ^ N, fun r hr => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (δ * r) (by positivity) N
  have h2 : r ^ p ≤ r ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr hN
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δ ^ N)]

variable {n m q : ℕ}

namespace Division

variable (e : Division n m q) {a b : Fin m × Fin 3} (h : a ≠ b) (ν : Config m)

/-- The family with the weight `θ` is bounded in `L²` near the direction, for small `s`. -/
def IsBoundedNear (θ : Config n → ℝ) (t : ℝ) (W : ℝ → Config n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ s ∈ Set.Ioc 0 t,
    eLpNorm (fun x => θ x • W s x) 2 (volume.restrict (e.patch ν t)) ≤ C

variable {e h ν} {t t' A A' D p β : ℝ} {θ θ' : Config n → ℝ} {W V : ℝ → Config n → ℂ}
  {σ : ℝ → Config n → ℝ} {k : ℕ}

lemma IsBoundedNear.mono (h1 : e.IsBoundedNear ν θ t W) (ht' : 0 < t') (htt : t' ≤ t) :
    e.IsBoundedNear ν θ t' W := by
  obtain ⟨C, h1⟩ := h1
  exact ⟨C, fun s hs => (eLpNorm_mono_measure _
    (Measure.restrict_mono (e.patch_mono ht' htt) le_rfl)).trans (h1 s ⟨hs.1, hs.2.trans htt⟩)⟩

lemma IsBoundedNear.memLp (h1 : e.IsBoundedNear ν θ t W) {s : ℝ} (hs : s ∈ Set.Ioc 0 t) :
    MemLp (fun x => θ x • W s x) 2 (volume.restrict (e.patch ν t)) := by
  obtain ⟨C, h1⟩ := h1
  exact (h1 s hs).trans_lt ENNReal.coe_lt_top

lemma IsBoundedNear.sub (h1 : e.IsBoundedNear ν θ t W) (h2 : e.IsBoundedNear ν θ t V) :
    e.IsBoundedNear ν θ t fun s x => W s x - V s x := by
  obtain ⟨C, h1⟩ := h1
  obtain ⟨C', h2⟩ := h2
  refine ⟨C + C', fun s hs => ?_⟩
  simp only [smul_sub]
  rw [ENNReal.coe_add]
  exact (eLpNorm_sub_le one_le_two).trans (add_le_add (h1 s hs) (h2 s hs))

lemma IsBoundedNear.add (h1 : e.IsBoundedNear ν θ t W) (h2 : e.IsBoundedNear ν θ t V) :
    e.IsBoundedNear ν θ t fun s x => W s x + V s x := by
  obtain ⟨C, h1⟩ := h1
  obtain ⟨C', h2⟩ := h2
  refine ⟨C + C', fun s hs => ?_⟩
  simp only [smul_add]
  rw [ENNReal.coe_add]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (h1 s hs) (h2 s hs))

lemma IsBoundedNear.turned (hν : ‖ν‖ = 1) (ht : 0 < t) (hθ : ∀ s x, θ (e.turn h s x) = θ x)
    (h1 : e.IsBoundedNear ν θ t W) : e.IsBoundedNear ν θ (t / 2) (e.turned h W) := by
  have h3 := h1
  obtain ⟨C, h1⟩ := h1
  refine ⟨C, fun s hs => ?_⟩
  have hs' : s ∈ Set.Ioc 0 t := ⟨hs.1, hs.2.trans (by linarith)⟩
  have h2 : (fun x => θ x • e.turned h W s x) = (fun x => θ x • W s x) ∘ e.turn h s := by
    funext x
    simp only [Function.comp, hθ, Division.turned]
  rw [h2]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl)).trans
    ((eLpNorm_comp_measurePreserving (h3.memLp hs').aestronglyMeasurable
      ((e.measurePreserving_turn h s).restrict_preimage e.measurableSet_patch)).trans_le (h1 s hs'))
  exact e.turn_mem_patch h hν ht hx (by rw [abs_of_pos hs.1]; exact hs.2)

/-- A product with a factor that is bounded by the quotient of two weights. -/
lemma IsBoundedNear.smul (h1 : e.IsBoundedNear ν θ t W) (hσ : ∀ s, Measurable (σ s))
    (hθ : Measurable θ) (hθ' : Measurable θ') (hθ0 : ∀ x ∈ e.patch ν t, 0 < θ x) {C : ℝ}
    (h2 : ∀ s ∈ Set.Ioc 0 t, ∀ x ∈ e.patch ν t, |θ' x * σ s x| ≤ C * θ x) :
    e.IsBoundedNear ν θ' t fun s x => σ s x • W s x := by
  have h4 := h1
  obtain ⟨C', h1⟩ := h1
  refine ⟨C.toNNReal * C', fun s hs => ?_⟩
  have h3 : ∀ x ∈ e.patch ν t, θ' x • σ s x • W s x = (θ' x * σ s x * (θ x)⁻¹) • θ x • W s x :=
    fun x hx => by rw [smul_smul, smul_smul, inv_mul_cancel_right₀ (hθ0 x hx).ne']
  have m1 : AEStronglyMeasurable (fun x => θ' x • σ s x • W s x)
      (volume.restrict (e.patch ν t)) :=
    (((hθ'.mul (hσ s)).mul hθ.inv).aestronglyMeasurable.smul
      (h4.memLp hs).aestronglyMeasurable).congr
        ((ae_restrict_of_forall_mem e.measurableSet_patch fun x hx => (h3 x hx).symm))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul m1
    (ae_restrict_of_forall_mem e.measurableSet_patch fun x hx => ?_) 2).trans
      ((mul_le_mul_right (h1 s hs) _).trans_eq (by push_cast; rfl))
  rw [smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hθ0 x hx).le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h2 s hs x hx) (norm_nonneg _)

/-! ## The two weights -/

variable (e)

/-- The weight `e^{ρ|X| + β|y|}`. -/
def looseWeight (ρ β : ℝ) (x : Config n) : ℝ :=
  Real.exp (ρ * ‖e.leaving x‖ + β * ‖e.staying x‖)

/-- The weight `e^{D|X|} |X|^{-A}`. -/
def sharpWeight (D A : ℝ) (x : Config n) : ℝ :=
  Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖)

lemma measurable_looseWeight (ρ β : ℝ) : Measurable (e.looseWeight ρ β) := by
  have h1 := e.continuous_leaving.norm.measurable
  have h2 := e.continuous_staying.norm.measurable
  exact Real.measurable_exp.comp ((h1.const_mul _).add (h2.const_mul _))

lemma measurable_sharpWeight (D A : ℝ) : Measurable (e.sharpWeight D A) := by
  have h1 := e.continuous_leaving.norm.measurable
  exact Real.measurable_exp.comp
    ((h1.const_mul _).sub ((Real.measurable_log.comp h1).const_mul _))

lemma looseWeight_turn (ρ β s : ℝ) (x : Config n) :
    e.looseWeight ρ β (e.turn h s x) = e.looseWeight ρ β x := by
  rw [looseWeight, looseWeight, norm_leaving_turn, staying_turn]

lemma sharpWeight_turn (D A s : ℝ) (x : Config n) :
    e.sharpWeight D A (e.turn h s x) = e.sharpWeight D A x := by
  rw [sharpWeight, sharpWeight, norm_leaving_turn]

variable (h ν)

/-- The family has every exponent below `D` in `|X|`, and the exponent `β` in `|y|`. -/
def IsLoose (D β : ℝ) (W : ℝ → Config n → ℂ) : Prop :=
  ∃ t > 0, ∀ ρ < D, e.IsBoundedNear ν (e.looseWeight ρ β) t W

/-- The family has the exponent `D` in `|X|` with the polynomial loss `A`. -/
def IsSharp (D A : ℝ) (W : ℝ → Config n → ℂ) : Prop :=
  ∃ t > 0, e.IsBoundedNear ν (e.sharpWeight D A) t W

/-- The family and its first `k` difference quotients have the exponent `D` with the loss `A`, and
every smaller exponent with a weight in `y`. -/
def HasBounds (D β A : ℝ) : ℕ → (ℝ → Config n → ℂ) → Prop
  | 0, W => e.IsLoose ν D β W ∧ e.IsSharp ν D A W
  | k + 1, W => (e.IsLoose ν D β W ∧ e.IsSharp ν D A W) ∧ HasBounds D β A k (e.turnDiff h W)

variable {e h ν}

lemma IsLoose.sub (h1 : e.IsLoose ν D β W) (h2 : e.IsLoose ν D β V) :
    e.IsLoose ν D β fun s x => W s x - V s x := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  exact ⟨min t t', by positivity, fun ρ hρ =>
    ((h1 ρ hρ).mono (by positivity) (min_le_left _ _)).sub
      ((h2 ρ hρ).mono (by positivity) (min_le_right _ _))⟩

lemma IsLoose.add (h1 : e.IsLoose ν D β W) (h2 : e.IsLoose ν D β V) :
    e.IsLoose ν D β fun s x => W s x + V s x := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  exact ⟨min t t', by positivity, fun ρ hρ =>
    ((h1 ρ hρ).mono (by positivity) (min_le_left _ _)).add
      ((h2 ρ hρ).mono (by positivity) (min_le_right _ _))⟩

lemma IsLoose.turned (hν : ‖ν‖ = 1) (h1 : e.IsLoose ν D β W) :
    e.IsLoose ν D β (e.turned h W) := by
  obtain ⟨t, ht, h1⟩ := h1
  exact ⟨t / 2, by positivity, fun ρ hρ => (h1 ρ hρ).turned hν ht fun s x =>
    e.looseWeight_turn ρ β s x⟩

lemma IsSharp.sub (h1 : e.IsSharp ν D A W) (h2 : e.IsSharp ν D A V) :
    e.IsSharp ν D A fun s x => W s x - V s x := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  exact ⟨min t t', by positivity, (h1.mono (by positivity) (min_le_left _ _)).sub
    (h2.mono (by positivity) (min_le_right _ _))⟩

lemma IsSharp.add (h1 : e.IsSharp ν D A W) (h2 : e.IsSharp ν D A V) :
    e.IsSharp ν D A fun s x => W s x + V s x := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  exact ⟨min t t', by positivity, (h1.mono (by positivity) (min_le_left _ _)).add
    (h2.mono (by positivity) (min_le_right _ _))⟩

lemma IsSharp.turned (hν : ‖ν‖ = 1) (h1 : e.IsSharp ν D A W) :
    e.IsSharp ν D A (e.turned h W) := by
  obtain ⟨t, ht, h1⟩ := h1
  exact ⟨t / 2, by positivity, h1.turned hν ht fun s x => e.sharpWeight_turn D A s x⟩

/-- A bounded symbol does not change the exponents below `D`. -/
lemma IsLoose.smul (hν : ‖ν‖ = 1) (h1 : e.IsLoose ν D β W) (h2 : e.IsBoundedSymbol ν p σ) :
    e.IsLoose ν D β fun s x => σ s x • W s x := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨hσ, t', ht', C, h2⟩ := h2
  set t₀ := min (min t t') (1 / 2) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have h3 : t₀ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have h4 : t₀ ≤ t' := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨t₀, ht₀0, fun ρ hρ => ?_⟩
  obtain ⟨ρ', h5, h6⟩ := exists_between hρ
  obtain ⟨M, hM⟩ := exists_rpow_le_exp p (sub_pos.2 h5)
  refine ((h1 ρ' h6).mono ht₀0 h3).smul (C := |C| * M) hσ (e.measurable_looseWeight _ _)
    (e.measurable_looseWeight _ _) (fun x _ => Real.exp_pos _) fun s hs x hx => ?_
  have h7 := (e.patch_geometry hν ht₀0 (min_le_right _ _) hx).1
  have h8 := h2 s ⟨hs.1, hs.2.trans h4⟩ x (e.patch_mono ht₀0 h4 hx)
  have h9 : 0 < e.looseWeight ρ β x := Real.exp_pos _
  have h10 : e.looseWeight ρ' β x = Real.exp ((ρ' - ρ) * ‖e.leaving x‖) * e.looseWeight ρ β x := by
    rw [looseWeight, looseWeight, ← Real.exp_add]
    congr 1
    ring
  rw [abs_mul, abs_of_pos h9, h10]
  have h11 := mul_le_mul (le_abs_self C) (hM _ h7) (by positivity) (abs_nonneg C)
  have h12 := mul_le_mul_of_nonneg_left (h8.trans h11) h9.le
  linarith

/-- A symbol of degree `p` adds `p` to the loss. -/
lemma IsSharp.smul (hν : ‖ν‖ = 1) (h1 : e.IsSharp ν D A W) (h2 : e.IsBoundedSymbol ν p σ) :
    e.IsSharp ν D (A + p) fun s x => σ s x • W s x := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨hσ, t', ht', C, h2⟩ := h2
  set t₀ := min (min t t') (1 / 2) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have h3 : t₀ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have h4 : t₀ ≤ t' := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨t₀, ht₀0, (h1.mono ht₀0 h3).smul (C := C) hσ (e.measurable_sharpWeight _ _)
    (e.measurable_sharpWeight _ _) (fun x _ => Real.exp_pos _) fun s hs x hx => ?_⟩
  have h7 := (e.patch_geometry hν ht₀0 (min_le_right _ _) hx).1
  have h8 := h2 s ⟨hs.1, hs.2.trans h4⟩ x (e.patch_mono ht₀0 h4 hx)
  have h9 : 0 < e.sharpWeight D (A + p) x := Real.exp_pos _
  have h10 : e.sharpWeight D A x = ‖e.leaving x‖ ^ p * e.sharpWeight D (A + p) x := by
    rw [sharpWeight, sharpWeight, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    congr 1
    ring
  rw [abs_mul, abs_of_pos h9, h10]
  linarith [mul_le_mul_of_nonneg_left h8 h9.le]

/-! ## Rules for the bounds -/

lemma HasBounds.loose (h1 : e.HasBounds h ν D β A k W) : e.IsLoose ν D β W := by
  cases k with
  | zero => exact h1.1
  | succ k => exact h1.1.1

lemma HasBounds.sharp (h1 : e.HasBounds h ν D β A k W) : e.IsSharp ν D A W := by
  cases k with
  | zero => exact h1.2
  | succ k => exact h1.1.2

lemma HasBounds.of_succ (h1 : e.HasBounds h ν D β A (k + 1) W) : e.HasBounds h ν D β A k W := by
  induction k generalizing W with
  | zero => exact h1.1
  | succ k ih => exact ⟨h1.1, ih h1.2⟩

lemma HasBounds.sub (h1 : e.HasBounds h ν D β A k W) (h2 : e.HasBounds h ν D β A k V) :
    e.HasBounds h ν D β A k fun s x => W s x - V s x := by
  induction k generalizing W V with
  | zero => exact ⟨h1.1.sub h2.1, h1.2.sub h2.2⟩
  | succ k ih =>
    refine ⟨⟨h1.1.1.sub h2.1.1, h1.1.2.sub h2.1.2⟩, ?_⟩
    rw [e.turnDiff_sub]
    exact ih h1.2 h2.2

lemma HasBounds.add (h1 : e.HasBounds h ν D β A k W) (h2 : e.HasBounds h ν D β A k V) :
    e.HasBounds h ν D β A k fun s x => W s x + V s x := by
  induction k generalizing W V with
  | zero => exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  | succ k ih =>
    refine ⟨⟨h1.1.1.add h2.1.1, h1.1.2.add h2.1.2⟩, ?_⟩
    rw [e.turnDiff_add]
    exact ih h1.2 h2.2

lemma HasBounds.turned (hν : ‖ν‖ = 1) (h1 : e.HasBounds h ν D β A k W) :
    e.HasBounds h ν D β A k (e.turned h W) := by
  induction k generalizing W with
  | zero => exact ⟨h1.1.turned hν, h1.2.turned hν⟩
  | succ k ih => exact ⟨⟨h1.1.1.turned hν, h1.1.2.turned hν⟩, ih h1.2⟩

/-- A symbol of degree `p` adds `p` to the loss. -/
lemma HasBounds.smul (hν : ‖ν‖ = 1) (h1 : e.HasBounds h ν D β A k W)
    (h2 : e.IsSymbol h ν p k σ) : e.HasBounds h ν D β (A + p) k fun s x => σ s x • W s x := by
  induction k generalizing W σ with
  | zero => exact ⟨h1.1.smul hν h2, h1.2.smul hν h2⟩
  | succ k ih =>
    refine ⟨⟨h1.1.1.smul hν h2.1, h1.1.2.smul hν h2.1⟩, ?_⟩
    rw [e.turnDiff_smul]
    exact (ih (h1.of_succ.turned hν) h2.2).add (ih h1.2 h2.of_succ)

/-! ## Families in `H²` -/

variable {mol : Molecule} {E : ℝ} {L : ℝ → Config n → ℂ}
  {g : ℝ → Fin n × Fin 3 → Config n → ℂ} {κ c : ℝ}

/-- The difference quotients of a family in `H²` are in `H²`. -/
lemma hasH2Laplacian_turnDiff (hW : ∀ s, HasH2Laplacian (W s) (g s) (L s)) (s : ℝ) :
    HasH2Laplacian (e.turnDiff h W s) (fun i x => s⁻¹ • ((∑ j, e.turn h s
      (EuclideanSpace.single i 1) j • g s j (e.turn h s x)) - g s i x)) (e.turnDiff h L s) :=
  (((hW s).comp_isometry (e.turn h s)).sub (hW s)).const_smul s⁻¹

/-- The equation of the difference quotients. -/
lemma shifted_turnDiff (mol : Molecule) (E : ℝ) (W L : ℝ → Config n → ℂ) :
    (fun s => mol.shifted E (e.turnDiff h W s) (e.turnDiff h L s)) = fun s x =>
      e.turnDiff h (fun s => mol.shifted E (W s) (L s)) s x -
        e.turnDiff h (fun _ => mol.coulombEnergy) s x • e.turned h W s x := by
  funext s x
  simp only [Molecule.shifted, Division.turnDiff, Division.turned, smul_eq_mul]
  module

/-- The difference quotients of a family have every smaller exponent. -/
lemma IsLoose.turnDiff (hν : ‖ν‖ = 1) (hD : 0 < D) (hβ : 0 ≤ β)
    (hW : ∀ s, HasH2Laplacian (W s) (g s) (L s)) (h1 : e.IsLoose ν D β W)
    (h2 : e.IsLoose ν D β fun s => mol.shifted E (W s) (L s)) :
    e.IsLoose ν D β (e.turnDiff h W) := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  set t₀ := min (min t t') (1 / 2) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have h3 : t₀ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have h4 : t₀ ≤ t' := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨t₀ / 8, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨ρ', h5, h6⟩ := exists_between (max_lt hρ hD)
  obtain ⟨K, hK⟩ := exists_turnDiff_le h hν mol E ht₀0 (min_le_right _ _) (le_max_right ρ 0) h5 hβ
  have h7 := (h1 ρ' h6).mono ht₀0 h3
  have h8 := (h2 ρ' h6).mono ht₀0 h4
  have h9 := fun s (hs : s ∈ Set.Ioc 0 (t₀ / 8)) =>
    have hs' : s ∈ Set.Ioc 0 t₀ := ⟨hs.1, hs.2.trans (by linarith)⟩
    hK _ _ _ (hW s) (h7.memLp hs') (h8.memLp hs') s hs
  obtain ⟨C, h7⟩ := h7
  obtain ⟨C', h8⟩ := h8
  have h10 : e.IsBoundedNear ν (e.looseWeight (max ρ 0) β) (t₀ / 8) (e.turnDiff h W) :=
    ⟨K * (C + C'), fun s hs => by
      have hs' : s ∈ Set.Ioc 0 t₀ := ⟨hs.1, hs.2.trans (by linarith)⟩
      push_cast
      exact (h9 s hs).trans (mul_le_mul_right (add_le_add (h7 s hs') (h8 s hs')) _)⟩
  have h11 := h10.smul (σ := fun _ _ => 1) (θ' := e.looseWeight ρ β) (C := 1)
    (fun _ => measurable_const) (e.measurable_looseWeight _ _) (e.measurable_looseWeight _ _)
    (fun x _ => Real.exp_pos _) fun s _ x _ => by
      rw [mul_one, one_mul, abs_of_pos (show 0 < e.looseWeight ρ β x from Real.exp_pos _)]
      exact Real.exp_le_exp.2 (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) le_rfl)
  simpa only [one_smul] using h11

/-- **The estimate with a polynomial loss, for a family.** -/
theorem IsSharp.of_shifted (hWI : WeightedIdentity) (mol : Molecule) (e : Division n m q)
    (hc : 0 < c) (hD : 0 < D) : ∃ A₀ > 0, ∀ A ≥ A₀, ∀ (E : ℝ) {ν : Config m} {κ β : ℝ}
      {W L : ℝ → Config n → ℂ} {g : ℝ → Fin n × Fin 3 → Config n → ℂ}, ‖ν‖ = 1 → 0 < κ → 0 < β →
      IsSeparatedNear ν κ c → (∀ s, HasH2Laplacian (W s) (g s) (L s)) → e.IsLoose ν D β W →
      e.IsLoose ν D β (fun s => mol.shifted E (W s) (L s)) →
      e.IsSharp ν D A (fun s => mol.shifted E (W s) (L s)) → e.IsSharp ν D (A + 1) W := by
  obtain ⟨A₀, hA₀, h1⟩ := exists_cone_estimate hWI mol e hc hD
  refine ⟨A₀, hA₀, fun A hA E ν κ β W L g hν hκ hβ hsep hW hl hl' hs' => ?_⟩
  obtain ⟨R₀, hR₀, h2⟩ := h1 A hA
  obtain ⟨t₁, ht₁, b₁⟩ := hl
  obtain ⟨t₂, ht₂, b₂⟩ := hl'
  obtain ⟨t₃, ht₃, b₃⟩ := hs'
  set t := min t₁ (min t₂ t₃) with ht
  have ht0 : 0 < t := by positivity
  have b₁ := fun ρ (hρ : ρ < D) => (b₁ ρ hρ).mono ht0 (min_le_left _ _)
  have b₂ := fun ρ (hρ : ρ < D) =>
    (b₂ ρ hρ).mono ht0 ((min_le_right _ _).trans (min_le_left _ _))
  have b₃ := b₃.mono ht0 ((min_le_right _ _).trans (min_le_right _ _))
  set κ' := min (min t κ) (min (1 / 2) (c ^ 2 / 32)) with hκ'
  have hκ0 : 0 < κ' := by positivity
  have hκt : κ' ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have hκκ : κ' ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ2 : κ' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκc : κ' ≤ c ^ 2 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  set R := max R₀ t⁻¹ with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨ε₀, hε₀, C, h3⟩ := h2 E hν hκ0 hκ2 hβ (by nlinarith)
    (fun X hX => hsep X ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X)).trans hX))
    (le_max_left R₀ t⁻¹)
  have hsub : coneRegion e ν κ' (2 * R) ⊆ e.patch ν t := fun x hx =>
    ⟨((le_max_right R₀ t⁻¹).trans (by linarith)).trans hx.1,
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)).trans hx.2⟩
  have hmono : ∀ f : Config n → ℂ, eLpNorm f 2 (volume.restrict (coneRegion e ν κ' (2 * R))) ≤
      eLpNorm f 2 (volume.restrict (e.patch ν t)) := fun f =>
    eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  set t' := min (κ' / 16) (8 * R)⁻¹ with ht'
  have ht'0 : 0 < t' := by positivity
  have ht'κ : t' ≤ κ' / 16 := min_le_left _ _
  have hsub' : e.patch ν t' ⊆ coneInterior e ν (κ' / 4) (2 * R) := fun x hx => by
    have h4 : 8 * R ≤ ‖x‖ := by
      refine le_trans ?_ hx.1
      rw [le_inv_comm₀ (by positivity) ht'0]
      exact min_le_right _ _
    refine ⟨by linarith, lt_of_lt_of_le ?_ hx.2⟩
    have h5 : 0 < ‖x‖ := by linarith
    nlinarith
  obtain ⟨C₁, c₁⟩ := b₁ (D - ε₀) (by linarith)
  obtain ⟨C₂, c₂⟩ := b₂ (D - ε₀) (by linarith)
  obtain ⟨C₃, c₃⟩ := b₃
  refine ⟨t', ht'0, C * (C₁ + C₂) + C₃, fun s hs => ?_⟩
  have hst : s ∈ Set.Ioc 0 t := ⟨hs.1, hs.2.trans (by linarith)⟩
  have h4 := h3 (W s) (L s) (g s) (hW s)
    (fun ε hε => (hmono _).trans_lt ((b₁ (D - ε) (by linarith)).memLp hst))
    (fun ε hε => (hmono _).trans_lt ((b₂ (D - ε) (by linarith)).memLp hst))
  have h5 : eLpNorm (fun x => e.sharpWeight D (A + 1) x • W s x) 2
      (volume.restrict (e.patch ν t')) = eLpNorm (fun x => (‖e.leaving x‖⁻¹ *
        Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖)) • W s x) 2
          (volume.restrict (e.patch ν t')) := by
    refine eLpNorm_congr_ae (ae_restrict_of_forall_mem e.measurableSet_patch fun x hx => ?_)
    have h6 : 0 < ‖e.leaving x‖ := by
      linarith [(e.patch_geometry hν ht'0 (by linarith) hx).1]
    have h7 : e.sharpWeight D (A + 1) x = ‖e.leaving x‖⁻¹ *
        Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖) := by
      rw [sharpWeight, ← Real.exp_log (inv_pos.2 h6), ← Real.exp_add, Real.log_inv]
      congr 1
      ring
    simp only [h7]
  rw [h5]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub' le_rfl)).trans (h4.trans ?_)
  push_cast
  exact add_le_add (mul_le_mul_right (add_le_add ((hmono _).trans (c₁ s hst))
    ((hmono _).trans (c₂ s hst))) _) ((hmono _).trans (c₃ s hst))

/-- **The estimate with a polynomial loss, for all difference quotients.** The loss does not depend
on their number. -/
theorem HasBounds.of_shifted (hWI : WeightedIdentity) (mol : Molecule) (e : Division n m q)
    (hc : 0 < c) (hD : 0 < D) : ∃ A₀ > 0, ∀ A ≥ A₀, ∀ (E : ℝ) {a b : Fin m × Fin 3} (h : a ≠ b)
      {ν : Config m} {κ β : ℝ}, ‖ν‖ = 1 → 0 < κ → 0 < β → IsSeparatedNear ν κ c → ∀ (k : ℕ)
      {W L : ℝ → Config n → ℂ} {g : ℝ → Fin n × Fin 3 → Config n → ℂ},
      (∀ s, HasH2Laplacian (W s) (g s) (L s)) → e.IsLoose ν D β W →
      e.HasBounds h ν D β A k (fun s => mol.shifted E (W s) (L s)) →
      e.HasBounds h ν D β (A + 1) k W := by
  obtain ⟨A₀, hA₀, h1⟩ := IsSharp.of_shifted hWI mol e hc hD
  refine ⟨A₀, hA₀, fun A hA E a b h ν κ β hν hκ hβ hsep k => ?_⟩
  induction k with
  | zero => exact fun hW hl hS => ⟨hl, h1 A hA E hν hκ hβ hsep hW hl hS.1 hS.2⟩
  | succ k ih =>
    intro W L g hW hl hS
    refine ⟨⟨hl, h1 A hA E hν hκ hβ hsep hW hl hS.loose hS.sharp⟩, ?_⟩
    refine ih (hasH2Laplacian_turnDiff hW) (hl.turnDiff hν hD hβ.le hW hS.loose) ?_
    rw [shifted_turnDiff]
    have h2 := ((ih hW hl hS.of_succ).turned hν).smul hν
      (isSymbol_turnDiff_coulombEnergy hν hκ hc hsep mol)
    rw [add_neg_cancel_right] at h2
    exact hS.2.sub h2

end Division

end MolecularGround
