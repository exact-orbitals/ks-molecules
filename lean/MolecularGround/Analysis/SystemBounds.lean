module

public import MolecularGround.Analysis.ConeDifferences
public import MolecularGround.Analysis.ConeGeometry
public import MolecularGround.Analysis.FarRegion
public import MolecularGround.Analysis.StateSpace
public import MolecularGround.ConeExpansions

/-!
# The solutions of a system on a cone

The solutions of a system on a cone (`IsConeSystem`) and all their difference quotients along
rotations are at most of the order `e^{-D|X|} |X|^A` near every direction of the cone, where `A`
does not depend on the number of the differences (`IsConeSystem.hasBounds`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {E : ℝ} {u f : Config n → ℂ}

/-- A solution of an equation with a source agrees with a function in `H²` where a cutoff is one.
The function solves the same equation there. -/
theorem SolvesWithSource.exists_localized_of_cutoff (h : SolvesWithSource mol E u f)
    {Ω : Set (Config n)} (cΩ : IsClosed Ω) (hf : MemLp f 2 (volume.restrict Ω))
    {φ : Config n → ℝ} (hb : IsBoundedSmooth φ) {C : ℝ} (hφΔ : ∀ x, |Δ φ x| ≤ C)
    (hφz : ∀ x ∉ Ω, φ x = 0) :
    ∃ (W l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian W g l ∧
      ∀ x ∈ Ω, φ x = 1 → (∀ i, partialDeriv i φ x = 0) → Δ φ x = 0 →
        W x = u x ∧ mol.shifted E W l x = f x := by
  obtain ⟨g, hg⟩ := h.memH1
  have mΩ : MeasurableSet Ω := cΩ.measurableSet
  have hφt : tsupport φ ⊆ Ω := closure_minimal
    (fun x hx => by_contra fun h => hx (hφz x h)) cΩ
  -- The Laplacian of `u` on the region.
  set F : Config n → ℂ := fun x => (2 : ℝ) • ((mol.coulombEnergy x - E) • u x - f x) with hF
  set l : Config n → ℂ := Ω.indicator F with hl
  have hV : MemLp (fun x => (mol.coulombEnergy x - E) • u x) 2 volume := by
    refine ((hg.memLp_coulombEnergy_smul (mol := mol)).sub (hg.memLp.const_smul E)).ae_eq
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul]
  have hlm : MemLp l 2 volume := (memLp_indicator_iff_restrict mΩ.nullMeasurableSet).2
    (((hV.restrict Ω).sub hf).const_smul (2 : ℝ))
  have hweak : ∀ η : Config n → ℝ, IsTest η → tsupport η ⊆ tsupport φ →
      ∫ x, Δ η x • u x = ∫ x, η x • l x := by
    intro η hη hs
    have int : ∀ {b : Config n → ℝ} {v : Config n → ℂ}, IsTest b → LocallyIntegrable v volume →
        Integrable fun x => b x • v x := fun hb hv =>
      hv.integrable_smul_left_of_hasCompactSupport hb.smooth.continuous hb.compact
    have h1 : ∀ x, η x • l x = (2 : ℝ) • (η x • (mol.coulombEnergy x - E) • u x - η x • f x) := by
      intro x
      by_cases hx : x ∈ Ω
      · rw [hl, Set.indicator_of_mem hx]
        simp only [hF]
        module
      · have h2 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφt (hs h))
        simp only [h2, zero_smul, sub_zero, smul_zero]
    have i1 := int hη (hV.locallyIntegrable (by norm_num))
    have i2 := int hη h.locallyIntegrable
    have i3 : Integrable fun x => (-(1 / 2 : ℝ)) • Δ η x • u x :=
      (int hη.laplacian (hg.memLp.locallyIntegrable (by norm_num))).smul (-(1 / 2 : ℝ))
    have h2 := h.equation η hη
    have h3 : ∀ x, (mol.hamiltonian η x - E * η x) • u x = (-(1 / 2 : ℝ)) • Δ η x • u x +
        η x • (mol.coulombEnergy x - E) • u x := fun x => by
      simp only [Molecule.hamiltonian]
      module
    simp only [h3] at h2
    rw [integral_add i3 i1, integral_smul] at h2
    simp only [h1]
    rw [integral_smul, integral_sub i1 i2, ← h2]
    module
  have h4 : MemLp (fun x => φ x • l x + (2 : ℝ) • ∑ i, partialDeriv i φ x • g i x + Δ φ x • u x)
      2 volume := by
    have h5 : MemLp (fun x => ∑ i, partialDeriv i φ x • g i x) 2 volume :=
      memLp_finsetSum _ fun i _ => hb.memLp_deriv (hg.memLp_gradient i) i
    exact ((hb.memLp hlm).add (h5.const_smul (2 : ℝ))).add (memLp_smul_of_bounded
      (contDiff_laplacian hb.smooth).continuous.aestronglyMeasurable hφΔ hg.memLp)
  refine ⟨_, _, _, hg.smul_local_laplacian_of_memLp hlm hweak hb.smooth (hb.memLp hg.memLp)
    (fun i => (hg.mul hb).memLp_gradient i) h4, fun x hx h5 h6 h7 => ?_⟩
  refine ⟨by simp only [h5, one_smul], ?_⟩
  simp only [Molecule.shifted, h6, h7, h5, hl, Set.indicator_of_mem hx, hF, zero_smul,
    Finset.sum_const_zero]
  module

/-- A solution of an equation with a source agrees near a direction with a function in `H²` that
solves the same equation there. -/
theorem SolvesWithSource.exists_localized (h : SolvesWithSource mol E u f) (e : Division n m q)
    (ν : Config m) {t : ℝ} (ht : 0 < t) (hf : MemLp f 2 (volume.restrict (e.patch ν t))) :
    ∃ (W l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian W g l ∧
      ∀ x ∈ e.patch ν (t / 4), W x = u x ∧ mol.shifted E W l x = f x := by
  obtain ⟨ψ, φ, C, hC, hφ, -⟩ := exists_isCutoff e ν ht (inv_pos.2 ht)
  have hb : IsBoundedSmooth φ := ⟨hφ.smooth, ⟨1, fun x => by
    rw [abs_of_nonneg (hφ.nonneg x)]; exact hφ.le_one x⟩, ⟨C * C, fun i x =>
      (hφ.deriv_le i x).trans (mul_le_mul_of_nonneg_left (hφ.root_le x) hC)⟩⟩
  obtain ⟨W, l, g, hW, h1⟩ := h.exists_localized_of_cutoff (isClosed_coneRegion e ν t t⁻¹) hf hb
    hφ.laplacian_le hφ.eq_zero
  refine ⟨W, l, g, hW, fun x hx => ?_⟩
  have hx1 := e.patch_subset_coneInterior ht hx
  exact h1 x (e.patch_mono (by positivity) (by linarith) hx) (hφ.eq_one x hx1)
    (fun i => hφ.deriv_eq_zero i x (.inr hx1)) (hφ.laplacian_eq_zero x (.inr hx1))

namespace Division

variable {e : Division n m q} {a b : Fin m × Fin 3} {h : a ≠ b} {ν : Config m} {D β β' A A' p : ℝ}
  {W V : ℝ → Config n → ℂ} {k : ℕ} {θ θ' : Config n → ℝ} {t : ℝ}

/-! ## More rules for the bounds -/

/-- A smaller weight. -/
lemma IsBoundedNear.of_le (h1 : e.IsBoundedNear ν θ t W) (hθ : Measurable θ)
    (hθ' : Measurable θ') (h0 : ∀ x ∈ e.patch ν t, 0 < θ x) {C : ℝ}
    (h2 : ∀ x ∈ e.patch ν t, |θ' x| ≤ C * θ x) : e.IsBoundedNear ν θ' t W := by
  have h3 := h1.smul (σ := fun _ _ => 1) (θ' := θ') (C := C) (fun _ => measurable_const) hθ hθ' h0
    fun s _ x hx => by rw [mul_one]; exact h2 x hx
  simpa only [one_smul] using h3

lemma IsLoose.mono (h1 : e.IsLoose ν D β W) (hβ : β' ≤ β) : e.IsLoose ν D β' W := by
  obtain ⟨t, ht, h1⟩ := h1
  refine ⟨t, ht, fun ρ hρ => (h1 ρ hρ).of_le (C := 1) (e.measurable_looseWeight _ _)
    (e.measurable_looseWeight _ _) (fun x _ => Real.exp_pos _) fun x _ => ?_⟩
  rw [one_mul, abs_of_pos (show 0 < e.looseWeight ρ β' x from Real.exp_pos _)]
  exact Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)))

lemma IsSharp.mono (hν : ‖ν‖ = 1) (h1 : e.IsSharp ν D A W) (hA : A ≤ A') :
    e.IsSharp ν D A' W := by
  obtain ⟨t, ht, h1⟩ := h1
  have h2 : 0 < min t (1 / 2) := by positivity
  refine ⟨min t (1 / 2), h2, (h1.mono h2 (min_le_left _ _)).of_le (C := 1)
    (e.measurable_sharpWeight _ _) (e.measurable_sharpWeight _ _)
    (fun x _ => Real.exp_pos _) fun x hx => ?_⟩
  rw [one_mul, abs_of_pos (show 0 < e.sharpWeight D A' x from Real.exp_pos _)]
  exact Real.exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_right hA
    (Real.log_nonneg (e.patch_geometry hν h2 (min_le_right _ _) hx).1)) _)

lemma HasBounds.mono (hν : ‖ν‖ = 1) (h1 : e.HasBounds h ν D β A k W) (hβ : β' ≤ β)
    (hA : A ≤ A') : e.HasBounds h ν D β' A' k W := by
  induction k generalizing W with
  | zero => exact ⟨h1.1.mono hβ, h1.2.mono hν hA⟩
  | succ k ih => exact ⟨⟨h1.1.1.mono hβ, h1.1.2.mono hν hA⟩, ih h1.2⟩

/-- The families agree near the direction. -/
def AgreeAt (e : Division n m q) (ν : Config m) (W V : ℝ → Config n → ℂ) : Prop :=
  ∃ t > 0, ∀ s ∈ Set.Ioc 0 t, ∀ x ∈ e.patch ν t, W s x = V s x

lemma AgreeAt.turnDiff (hν : ‖ν‖ = 1) (h1 : e.AgreeAt ν W V) :
    e.AgreeAt ν (e.turnDiff h W) (e.turnDiff h V) := by
  obtain ⟨t, ht, h2⟩ := h1
  refine ⟨t / 2, by positivity, fun s hs x hx => ?_⟩
  have hs' : s ∈ Set.Ioc 0 t := ⟨hs.1, hs.2.trans (by linarith)⟩
  rw [Division.turnDiff, Division.turnDiff,
    h2 s hs' x (e.patch_mono (by positivity) (by linarith) hx),
    h2 s hs' _ (e.turn_mem_patch h hν ht hx (by rw [abs_of_pos hs.1]; exact hs.2))]

lemma IsBoundedNear.congr (h1 : e.IsBoundedNear ν θ t W)
    (h2 : ∀ s ∈ Set.Ioc 0 t, ∀ x ∈ e.patch ν t, W s x = V s x) : e.IsBoundedNear ν θ t V := by
  obtain ⟨C, h1⟩ := h1
  refine ⟨C, fun s hs => (eLpNorm_congr_ae ?_).trans_le (h1 s hs)⟩
  exact ae_restrict_of_forall_mem e.measurableSet_patch fun x hx => by simp only [h2 s hs x hx]

lemma IsLoose.congr (h1 : e.IsLoose ν D β W) (h2 : e.AgreeAt ν W V) : e.IsLoose ν D β V := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  have h3 : 0 < min t t' := by positivity
  exact ⟨min t t', h3, fun ρ hρ => ((h1 ρ hρ).mono h3 (min_le_left _ _)).congr
    fun s hs x hx => h2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ x
      (e.patch_mono h3 (min_le_right _ _) hx)⟩

lemma IsSharp.congr (h1 : e.IsSharp ν D A W) (h2 : e.AgreeAt ν W V) : e.IsSharp ν D A V := by
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  have h3 : 0 < min t t' := by positivity
  exact ⟨min t t', h3, (h1.mono h3 (min_le_left _ _)).congr
    fun s hs x hx => h2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ x
      (e.patch_mono h3 (min_le_right _ _) hx)⟩

lemma HasBounds.congr (hν : ‖ν‖ = 1) (h1 : e.HasBounds h ν D β A k W) (h2 : e.AgreeAt ν W V) :
    e.HasBounds h ν D β A k V := by
  induction k generalizing W V with
  | zero => exact ⟨h1.1.congr h2, h1.2.congr h2⟩
  | succ k ih => exact ⟨⟨h1.1.1.congr h2, h1.1.2.congr h2⟩, ih h1.2 (h2.turnDiff hν)⟩

lemma IsBoundedNear.const_mul (h1 : e.IsBoundedNear ν θ t W) (c : ℂ) :
    e.IsBoundedNear ν θ t fun s x => c * W s x := by
  obtain ⟨C, h1⟩ := h1
  refine ⟨‖c‖₊ * C, fun s hs => ?_⟩
  have h2 : (fun x => θ x • (c * W s x)) = c • fun x => θ x • W s x := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
  rw [h2, eLpNorm_const_smul, ENNReal.coe_mul]
  exact mul_le_mul_right (h1 s hs) _

lemma HasBounds.const_mul (h1 : e.HasBounds h ν D β A k W) (c : ℂ) :
    e.HasBounds h ν D β A k fun s x => c * W s x := by
  have h0 : ∀ {W : ℝ → Config n → ℂ}, e.IsLoose ν D β W ∧ e.IsSharp ν D A W →
      e.IsLoose ν D β (fun s x => c * W s x) ∧ e.IsSharp ν D A fun s x => c * W s x := by
    rintro W ⟨⟨t, ht, h1⟩, ⟨t', ht', h2⟩⟩
    exact ⟨⟨t, ht, fun ρ hρ => (h1 ρ hρ).const_mul c⟩, ⟨t', ht', h2.const_mul c⟩⟩
  induction k generalizing W with
  | zero => exact h0 h1
  | succ k ih =>
    refine ⟨h0 h1.1, ?_⟩
    have h2 : e.turnDiff h (fun s x => c * W s x) = fun s x => c * e.turnDiff h W s x := by
      funext s x
      simp only [Division.turnDiff, ← mul_sub, mul_smul_comm]
    rw [h2]
    exact ih h1.2

lemma HasBounds.sum {ι : Type*} {s : Finset ι} {W : ι → ℝ → Config n → ℂ}
    (h0 : e.HasBounds h ν D β A k fun _ _ => 0) (h1 : ∀ i ∈ s, e.HasBounds h ν D β A k (W i)) :
    e.HasBounds h ν D β A k fun t x => ∑ i ∈ s, W i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h1 i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h1 j (Finset.mem_insert_of_mem hj))

lemma hasBounds_zero : e.HasBounds h ν D β A k fun _ _ => 0 := by
  have h0 : ∀ θ t, e.IsBoundedNear ν θ t fun _ _ => 0 := fun θ t => ⟨0, fun s _ => by simp⟩
  have h1 : e.IsLoose ν D β (fun _ _ => 0) ∧ e.IsSharp ν D A fun _ _ => 0 :=
    ⟨⟨1, one_pos, fun ρ _ => h0 _ _⟩, ⟨1, one_pos, h0 _ _⟩⟩
  induction k with
  | zero => exact h1
  | succ k ih =>
    refine ⟨h1, ?_⟩
    have h2 : e.turnDiff h (fun _ _ => (0 : ℂ)) = fun _ _ => 0 := by
      funext s x
      simp [Division.turnDiff]
    rwa [h2]

/-! ## The sources -/

/-- A function of the electrons that stay, of polynomial growth, is a symbol. -/
lemma isSymbol_staying (hν : ‖ν‖ = 1) {g : Config q → ℝ} (hg : Continuous g) {C : ℝ} {p : ℕ}
    (h1 : ∀ y, |g y| ≤ C * (1 + ‖y‖) ^ p) : e.IsSymbol h ν p k fun _ x => g (e.staying x) := by
  have h0 : e.IsBoundedSymbol ν p fun _ x => g (e.staying x) := by
    refine ⟨fun _ => (hg.comp e.continuous_staying).measurable, 1 / 2, by positivity, |C| * 3 ^ p,
      fun s _ x hx => ?_⟩
    obtain ⟨h2, h3, -⟩ := e.patch_geometry hν (by positivity) le_rfl hx
    have h4 : 1 + ‖e.staying x‖ ≤ 3 * ‖e.leaving x‖ := by
      linarith [norm_staying_le e x]
    rw [Real.rpow_natCast, mul_assoc, ← mul_pow]
    exact (h1 _).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h4 p)
      (by positivity) (abs_nonneg C))
  cases k with
  | zero => exact h0
  | succ k =>
    refine ⟨h0, ?_⟩
    have h2 : e.turnDiff h (fun _ x => g (e.staying x)) = fun _ _ => 0 := by
      funext s x
      simp [Division.turnDiff, staying_turn]
    rw [h2]
    exact isSymbol_zero

/-- **The bounds of a source.** The loss is the same for all directions. -/
lemma HasBounds.sourceFactor (e : Division n m q) {𝒞 : Set (Config m)} (h𝒞 : IsOpen 𝒞) {d : ℕ}
    {S : Config m → Config q → ℂ} (hS : IsSourceFactor 𝒞 d S) : ∃ B : ℝ, ∀ {ν : Config m} {κ : ℝ},
      ‖ν‖ = 1 → 0 < κ → (∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞) →
      ∀ {a b : Fin m × Fin 3} {h : a ≠ b} {D β A : ℝ} {k : ℕ} {u : Config n → ℂ},
        e.HasBounds h ν D β A k (fun _ => u) →
          e.HasBounds h ν D β (A + B) k fun _ x => S (e.leaving x) (e.staying x) * u x := by
  classical
  obtain ⟨N, f, g, hf, hg, hSe⟩ := hS
  choose C p hC using fun j => (hg j).2
  refine ⟨d + ∑ j, (p j : ℝ), fun {ν κ} hν hκ hcone {a b h D β A k u} hu => ?_⟩
  set F : Fin N → Config n → ℝ := fun j x =>
    {x | e.leaving x ∈ 𝒞}.indicator (fun x => f j (e.leaving x)) x with hF
  have hF1 : ∀ j x, e.leaving x ∈ 𝒞 → F j x = f j (e.leaving x) := fun j x hx =>
    Set.indicator_of_mem (s := {x | e.leaving x ∈ 𝒞}) hx _
  have ho : IsOpen {x | e.leaving x ∈ 𝒞} := h𝒞.preimage e.continuous_leaving
  have hFm : ∀ j, Measurable (F j) := fun j =>
    ((((hf j).1.continuousOn).comp e.continuous_leaving.continuousOn
      fun x hx => hx).measurable_piecewise
      continuousOn_const ho.measurableSet)
  have h1 : ∀ j, e.HasBounds h ν D β (A + (d + ∑ j, (p j : ℝ))) k fun _ x =>
      F j x • (g j (e.staying x) * u x) := by
    intro j
    have h2 : ∀ (G : Config q → ℝ), Continuous G → (∀ y, |G y| ≤ ‖g j y‖) →
        e.HasBounds h ν D β (A + p j) k fun _ x => G (e.staying x) • u x := fun G hG hG' =>
      hu.smul hν (isSymbol_staying hν hG fun y => (hG' y).trans (hC j y))
    have h3 := (h2 (fun y => (g j y).re) (Complex.continuous_re.comp (hg j).1)
      fun y => Complex.abs_re_le_norm _).add ((h2 (fun y => (g j y).im)
        (Complex.continuous_im.comp (hg j).1) fun y => Complex.abs_im_le_norm _).const_mul
          Complex.I)
    have h4 : (fun (_ : ℝ) (x : Config n) => (g j (e.staying x)).re • u x +
        Complex.I * ((g j (e.staying x)).im • u x)) = fun _ x => g j (e.staying x) * u x := by
      funext _ x
      conv_rhs => rw [← Complex.re_add_im (g j (e.staying x))]
      simp only [Complex.real_smul]
      ring
    rw [h4] at h3
    have h5 : HasDegree 𝒞 (f j) (d : ℝ) := fun l X hX => by
      rw [(hf j).2 _ (Real.exp_pos l) X hX, smul_eq_mul, ← Real.exp_nat_mul]
    have h6 := h3.smul hν (isSymbol_of_hasDegree h𝒞 hν hκ hcone (hf j).1 h5
      (σ := fun _ => F j) (fun _ => hFm j) fun _ => hF1 j)
    refine h6.mono hν le_rfl ?_
    have h7 : (p j : ℝ) ≤ ∑ j, (p j : ℝ) :=
      Finset.single_le_sum (fun j _ => (p j).cast_nonneg) (Finset.mem_univ j)
    linarith
  refine (HasBounds.sum (s := Finset.univ) hasBounds_zero fun j _ => h1 j).congr hν
    ⟨min (1 / 2) κ, by positivity, fun s _ x hx => ?_⟩
  have h2 := e.patch_geometry hν (by positivity) (min_le_left _ _) hx
  have hX : e.leaving x ∈ 𝒞 := hcone _ (norm_pos_iff.1 (by linarith [h2.1]))
    ((mul_le_mul_of_nonneg_right (by linarith [min_le_right (1 / 2) κ]) (norm_nonneg _)).trans
      h2.2.2.1)
  simp only [hSe _ hX, Finset.sum_mul, hF1 _ x hX, smul_mul_assoc]

end Division

/-! ## The system -/

variable {e : Division n m q} {D L : ℝ} {𝒞 : Set (Config m)} {ι : Type} {grade : ι → ℕ}
  {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ} {v : ι → Config n → ℂ}

/-- A direction of the cone has a neighborhood in the cone where the electrons are separated. -/
lemma IsDirectionCone.exists_near (h𝒞 : IsDirectionCone 𝒞) {ν : Config m}
    (hν : ‖ν‖ = 1) (hν𝒞 : ν ∈ 𝒞) : ∃ κ > 0, κ ≤ 1 / 2 ∧
      (∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞) ∧ unitCap ν κ ⊆ 𝒞 ∧
        ∃ c > 0, IsSeparatedNear ν κ c := by
  obtain ⟨κ, hκ, hκ', h1⟩ := h𝒞.exists_round hν hν𝒞
  have h2 : unitCap ν κ ⊆ 𝒞 := fun X hX =>
    h1 X (norm_ne_zero_iff.1 (by rw [hX.1]; exact one_ne_zero)) (by rw [hX.1, mul_one]; exact hX.2)
  obtain ⟨c, hc, h3⟩ := exists_separation h𝒞 (isCompact_unitCap ν κ) h2
  refine ⟨κ, hκ, hκ', h1, h2, c, hc, fun X hX => ?_⟩
  rcases eq_or_ne X 0 with rfl | h0
  · simp only [norm_zero, mul_zero]
    exact ⟨fun j => norm_nonneg _, fun j k _ => norm_nonneg _⟩
  · exact h3 X (mem_coneOver_unitCap h0 hX)

/-- **The bounds of the solutions of a system.** The loss is the same for all directions near which
the electrons are separated in the same way. -/
theorem IsConeSystem.exists_hasBounds (hWI : WeightedIdentity)
    (h : IsConeSystem mol e D L 𝒞 grade lower S v) {c : ℝ} (hc : 0 < c) (i : ι) : ∃ A : ℝ,
      ∀ {ν : Config m} {κ : ℝ}, ‖ν‖ = 1 → 0 < κ → κ ≤ 1 / 2 →
        (∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞) → unitCap ν κ ⊆ 𝒞 →
        IsSeparatedNear ν κ c → ∃ β > 0, ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ),
          e.HasBounds hab ν D β A k fun _ => v i := by
  classical
  obtain ⟨A₀, hA₀, key⟩ := Division.HasBounds.of_shifted hWI mol e hc h.rate_pos
  induction hg : grade i using Nat.strong_induction_on generalizing i with
  | _ N ih =>
    have ih' : ∀ i', ∃ A : ℝ, i' ∈ lower i → ∀ {ν : Config m} {κ : ℝ}, ‖ν‖ = 1 → 0 < κ →
        κ ≤ 1 / 2 → (∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞) → unitCap ν κ ⊆ 𝒞 →
        IsSeparatedNear ν κ c → ∃ β > 0, ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ),
          e.HasBounds hab ν D β A k fun _ => v i' := fun i' => by
      by_cases hi' : i' ∈ lower i
      · obtain ⟨A, h1⟩ := ih _ (hg ▸ h.grade_lt i i' hi') i' rfl
        exact ⟨A, fun _ => h1⟩
      · exact ⟨0, fun h => absurd h hi'⟩
    choose A hA using ih'
    have h3 : ∀ i' j, ∃ B : ℝ, i' ∈ lower i → j < grade i - grade i' → ∀ {ν : Config m} {κ : ℝ},
        ‖ν‖ = 1 → 0 < κ → (∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞) →
        ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ) (β : ℝ),
          e.HasBounds hab ν D β (A i') k (fun _ => v i') → e.HasBounds hab ν D β (A i' + B) k
            fun _ x => S i i' j (e.leaving x) (e.staying x) * v i' x := fun i' j => by
      by_cases h4 : i' ∈ lower i ∧ j < grade i - grade i'
      · obtain ⟨B, hB⟩ := Division.HasBounds.sourceFactor e h.cone.isOpen
          (h.factor i i' h4.1 j h4.2)
        exact ⟨B, fun _ _ _ _ hν hκ hcone _ _ _ _ _ h5 => hB hν hκ hcone h5⟩
      · exact ⟨0, fun h5 h6 => absurd ⟨h5, h6⟩ h4⟩
    choose B hB using h3
    set A' : ℝ := ∑ i' ∈ lower i, ∑ j ∈ Finset.range (grade i - grade i'), |A i' + B i' j| with hA'
    refine ⟨max A₀ A' + 1, fun {ν κ} hν hκ hκ' hcone hcap hsep => ?_⟩
    have ih'' : ∀ i', ∃ β > 0, i' ∈ lower i → ∀ {a b : Fin m × Fin 3} (hab : a ≠ b)
        (k : ℕ), e.HasBounds hab ν D β (A i') k fun _ => v i' := fun i' => by
      by_cases hi' : i' ∈ lower i
      · obtain ⟨β, hβ, h1⟩ := hA i' hi' hν hκ hκ' hcone hcap hsep
        exact ⟨β, hβ, fun _ => h1⟩
      · exact ⟨1, one_pos, fun h => absurd h hi'⟩
    choose β hβ hA using ih''
    -- The weight of the function itself.
    obtain ⟨b₀, hb₀, h1⟩ : ∃ b > 0, e.IsLoose ν D b fun _ => v i := by
      obtain ⟨b, hb, h1⟩ := h.weight i _ hcap (isCompact_unitCap ν κ)
      refine ⟨b, hb, κ, hκ, fun ρ hρ => ?_⟩
      have h2 := h1 (D - ρ) (sub_pos.2 hρ)
      rw [sub_sub_cancel] at h2
      have h3 : e.patch ν κ ⊆ {x | e.leaving x ∈ coneOver (unitCap ν κ)} := fun x hx => by
        have h4 := e.patch_geometry hν hκ hκ' hx
        exact mem_coneOver_unitCap (norm_pos_iff.1 (by linarith [h4.1])) h4.2.2.1
      have h4 := h2.mono_measure (Measure.restrict_mono h3 le_rfl)
      exact ⟨_, fun s _ => (ENNReal.coe_toNNReal h4.eLpNorm_ne_top).ge⟩
    -- The source.
    set f : Config n → ℂ := fun x => ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
      S i i' k (e.leaving x) (e.staying x) * v i' x with hf
    obtain ⟨β', hβ', hβb, h2⟩ : ∃ β' > 0, β' ≤ b₀ ∧ ∀ {a b : Fin m × Fin 3}
        (hab : a ≠ b) (k : ℕ), e.HasBounds hab ν D β' A' k fun _ => f := by
      obtain ⟨β₁, hβ₁, h4⟩ := exists_pos_forall_le (f := fun i' : lower i => β i') fun i' => hβ i'
      refine ⟨min b₀ β₁, by positivity, min_le_left _ _, fun hab k => ?_⟩
      refine Division.HasBounds.sum Division.hasBounds_zero fun i' hi' =>
        Division.HasBounds.sum Division.hasBounds_zero fun j hj => ?_
      refine (hB i' j hi' (Finset.mem_range.1 hj) hν hκ hcone hab k _ (hA i' hi' hab k)).mono hν
        ((min_le_right _ _).trans (h4 ⟨i', hi'⟩)) ((le_abs_self _).trans ?_)
      exact (Finset.single_le_sum (f := fun j => |A i' + B i' j|) (fun j _ => abs_nonneg _)
        hj).trans (Finset.single_le_sum (f := fun i' => ∑ j ∈ Finset.range (grade i - grade i'),
          |A i' + B i' j|) (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hi')
    refine ⟨β', hβ', fun hab k => ?_⟩
    have h3 := (h2 hab k).mono hν le_rfl (le_max_right A₀ A')
    -- The function near the direction.
    obtain ⟨t, ht, h4⟩ := h3.loose
    have h5 := ((h4 0 h.rate_pos).of_le (θ' := fun _ => 1) (C := 1)
      (e.measurable_looseWeight _ _) measurable_const (fun x _ => Real.exp_pos _) fun x _ => by
        rw [abs_one, one_mul]
        refine Real.one_le_exp ?_
        have := norm_nonneg (e.staying x)
        positivity).memLp ⟨ht, le_rfl⟩
    simp only [one_smul] at h5
    obtain ⟨W, l, g, hW, h6⟩ := (h.equation i).exists_localized e ν ht h5
    refine (key _ (le_max_left _ _) (L - 1 / 2 * D ^ 2) hab hν hκ hβ' hsep k (W := fun _ => W)
      (L := fun _ => l) (g := fun _ => g) (fun _ => hW) ?_ ?_).congr hν
        ⟨t / 4, by positivity, fun s _ x hx => (h6 x hx).1⟩
    · exact (h1.mono hβb).congr ⟨t / 4, by positivity, fun s _ x hx => (h6 x hx).1.symm⟩
    · exact h3.congr hν ⟨t / 4, by positivity, fun s _ x hx => (h6 x hx).2.symm⟩

/-- The bounds near one direction. -/
theorem IsConeSystem.hasBounds (hWI : WeightedIdentity)
    (h : IsConeSystem mol e D L 𝒞 grade lower S v) {ν : Config m} (hν : ‖ν‖ = 1) (hν𝒞 : ν ∈ 𝒞)
    (i : ι) : ∃ β > 0, ∃ A : ℝ,
      ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ), e.HasBounds hab ν D β A k fun _ => v i := by
  obtain ⟨κ, hκ, hκ', hcone, hcap, c, hc, hsep⟩ := h.cone.exists_near hν hν𝒞
  obtain ⟨A, h1⟩ := h.exists_hasBounds hWI hc i
  obtain ⟨β, hβ, h2⟩ := h1 hν hκ hκ' hcone hcap hsep
  exact ⟨β, hβ, A, h2⟩

/-- **One loss for a compact set of directions.** -/
theorem IsConeSystem.exists_hasBounds_of_isCompact (hWI : WeightedIdentity)
    (h : IsConeSystem mol e D L 𝒞 grade lower S v) (i : ι) {P : Set (Config m)}
    (hP : IsCompact P) (hP𝒞 : P ⊆ 𝒞) (hP1 : ∀ ν ∈ P, ‖ν‖ = 1) : ∃ A : ℝ, ∀ ν ∈ P,
      ∃ β > 0, ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ),
        e.HasBounds hab ν D β A k fun _ => v i := by
  refine hP.induction_on (p := fun T => ∃ A : ℝ, ∀ ν ∈ T, ν ∈ P → ∃ β > 0,
    ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ), e.HasBounds hab ν D β A k fun _ => v i)
    ⟨0, fun _ h => h.elim⟩ (fun T T' hT ⟨A, hA⟩ => ⟨A, fun ν hν => hA ν (hT hν)⟩) ?_ ?_ |>.imp
      fun A hA ν hν => hA ν hν hν
  · rintro T T' ⟨A, hA⟩ ⟨A', hA'⟩
    refine ⟨max A A', fun ν hν hνP => ?_⟩
    rcases hν with hν | hν
    · obtain ⟨β, hβ, h1⟩ := hA ν hν hνP
      exact ⟨β, hβ, fun hab k => (h1 hab k).mono (hP1 ν hνP) le_rfl (le_max_left _ _)⟩
    · obtain ⟨β, hβ, h1⟩ := hA' ν hν hνP
      exact ⟨β, hβ, fun hab k => (h1 hab k).mono (hP1 ν hνP) le_rfl (le_max_right _ _)⟩
  · intro ν hν
    obtain ⟨κ, hκ, hκ', hcone, hcap, c, hc, hsep⟩ := h.cone.exists_near (hP1 ν hν) (hP𝒞 hν)
    obtain ⟨A, h1⟩ := h.exists_hasBounds hWI hc i
    refine ⟨Metric.ball ν (κ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ν (by
      positivity)), A, fun ν' hν' hν'P => ?_⟩
    -- The round cone about a direction close by is part of the round cone about `ν`.
    have h2 : ∀ X, (1 - κ / 2) * ‖X‖ ≤ ⟪ν', X⟫_ℝ → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ := fun X hX => by
      have h3 : ⟪ν' - ν, X⟫_ℝ ≤ κ / 2 * ‖X‖ := (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.1 hν').le (norm_nonneg _))
      rw [inner_sub_left] at h3
      linarith
    refine h1 (hP1 ν' hν'P) (half_pos hκ) (by linarith) (fun X h0 hX => hcone X h0 (h2 X hX))
      (fun X hX => hcap ⟨hX.1, ?_⟩) fun X hX => hsep X (h2 X hX)
    have h3 := h2 X (by rw [hX.1, mul_one]; exact hX.2)
    rwa [hX.1, mul_one] at h3

end MolecularGround
