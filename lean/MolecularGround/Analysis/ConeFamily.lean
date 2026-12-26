module

public import MolecularGround.Analysis.ConeAverages
public import MolecularGround.Analysis.FarResidual

/-!
# The scaled averages of a solution

Let `W = e^{D|X|} |X|^γ`. The averages of a function `v` against `W` and the dilated test functions
`e^{-dl} a(e^{-l} X)` form the family `Division.family e h D v l a`. It says how `v` behaves at
distances of about `e^l`.

* `Division.family_split`: a factor `∑ f(X) g(y)` that is homogeneous of degree `κ` in `X` gives the
  factor `e^{κl}`.
* `IsConeFunction.remainder_order`: the size of the remainder of the Coulomb energy.
* `IsConeFunction.family_equation`: the equation of the family.
* `IsConeFunction.rest_order`, `IsConeFunction.rest_expansion`: the terms of this equation that are
  smaller by a factor `e^{-l}`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Weighted and dilated test functions -/

namespace IsConeExponent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 : Set (EuclideanSpace ℝ ι)}
  {γ : EuclideanSpace ℝ ι → ℝ} (h : IsConeExponent 𝒞 γ) (D l : ℝ)

/-- The product with the weight `e^{D|X|} |X|^{γ(X)}`. -/
def weighted : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D)

/-- The product of the weight with a dilated test function. -/
def scaled : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 := h.weighted D ∘ₗ OpenTest.dilate h.cone l

omit [DecidableEq ι] in
lemma scaled_apply (a : OpenTest 𝒞) : h.scaled D l a = h.weighted D (OpenTest.dilate h.cone l a) :=
  rfl

omit [DecidableEq ι] in
/-- Every test function is of the form `W a`. -/
lemma exists_scaled_eq (b : OpenTest 𝒞) :
    ∃ a : OpenTest 𝒞, h.scaled D 0 a = b ∧ ∀ x ∉ tsupport b, a x = 0 := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (expansionWeight D γ x)⁻¹) 𝒞 :=
    (h.contDiffOn_expansionWeight D).inv fun x _ => (Real.exp_pos _).ne'
  refine ⟨OpenTest.mul h.cone.isOpen h1 b, OpenTest.ext_of_mem fun x _ => ?_, fun x hx => ?_⟩
  · have h2 : expansionWeight D γ x ≠ 0 := (Real.exp_pos _).ne'
    simp only [scaled_apply, weighted, OpenTest.mul_apply, OpenTest.dilate_apply, mul_zero,
      neg_zero,
      Real.exp_zero, one_smul, one_mul]
    field_simp
  · rw [OpenTest.mul_apply, b.eq_zero x hx, mul_zero]

/-- The product with a homogeneous function. -/
lemma mul_scaled {f : EuclideanSpace ℝ ι → ℝ} {κ : ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞)
    (hd : HasDegree 𝒞 f κ) (a : OpenTest 𝒞) :
    OpenTest.mul h.cone.isOpen hf (h.scaled D l a) =
      Real.exp (κ * l) • h.scaled D l (OpenTest.mul h.cone.isOpen hf a) := by
  have h1 := OpenTest.mul_dilate h.cone l a hf hd
  rw [scaled_apply, scaled_apply, ← map_smul, ← h1]
  exact OpenTest.ext_of_mem fun x _ => mul_left_comm _ _ _

end IsConeExponent

variable {n m q : ℕ} {𝒞 : Set (Config m)} {γ : Config m → ℝ} {e : Division n m q} {D : ℝ}

namespace Division

/-! ## The family of averages -/

/-- The averages of `v` against the weight and dilated test functions. -/
def family (e : Division n m q) (h : IsConeExponent 𝒞 γ) (D : ℝ) (v : Config n → ℂ) (l : ℝ)
    (a : OpenTest 𝒞) : Decaying q := e.avg v (h.scaled D l a)

/-- The averages see `v` only over the cone. -/
lemma avg_congr {v v' : Config n → ℂ} (hv : ∀ x, e.leaving x ∈ 𝒞 → v x = v' x) (b : OpenTest 𝒞)
    (y : Config q) (X : Config m) : b X • v (e.join X y) = b X • v' (e.join X y) := by
  by_cases hX : X ∈ 𝒞
  · rw [hv _ (by rwa [leaving_join])]
  · rw [b.eq_zero X fun h => hX (b.2.2 h), zero_smul, zero_smul]

lemma IsAveraged.congr {v v' : Config n → ℂ} (h : IsAveraged e 𝒞 v)
    (hv : ∀ x, e.leaving x ∈ 𝒞 → v x = v' x) :
    IsAveraged e 𝒞 v' ∧ ∀ b : OpenTest 𝒞, e.avg v' b = e.avg v b := by
  have h1 : ∀ b : OpenTest 𝒞, e.average b v' = e.average b v := fun b => funext fun y =>
    integral_congr_ae (ae_of_all _ fun X => (avg_congr hv b y X).symm)
  refine ⟨⟨fun b => (h.integrable b).mono fun y hy => hy.congr (ae_of_all _ (avg_congr hv b y)),
    fun b => by rw [h1]; exact h.decay b⟩, fun b => by rw [avg, avg, h1]⟩

/-- **A factor that is homogeneous in `X`.** -/
lemma family_split (h : IsConeExponent 𝒞 γ) {v : Config n → ℂ} (hv : IsAveraged e 𝒞 v) {κ : ℝ}
    {s : Config m → Config q → ℂ} (hs : IsSplit 𝒞 κ s) :
    ∃ (ν : Type) (_ : Fintype ν) (G : ν → Decaying q →ₗ[ℂ] Decaying q)
      (T : ν → OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞),
      (∀ j, IsScaleMap (decayScale q) (decayScale q) (G j)) ∧ (∀ j, IsTestOp (T j)) ∧
      IsAveraged e 𝒞 (fun x => s (e.leaving x) (e.staying x) * v x) ∧
      ∀ l a, e.family h D (fun x => s (e.leaving x) (e.staying x) * v x) l a =
        ∑ j, (1 * ((Real.exp (κ * l) * l ^ 0 : ℝ) : ℂ)) • G j (e.family h D v l (T j a)) := by
  obtain ⟨ν, hν, f, g, hf, hg, hs⟩ := hs
  obtain ⟨h1, h2⟩ := hv.split h.cone.isOpen (fun j => (hf j).1) hg hs
  refine ⟨ν, hν, fun j => Decaying.mulBy (hg j), fun j => OpenTest.mul h.cone.isOpen (hf j).1,
    fun j => Decaying.isScaleMap_mulBy _, fun j => .mul h.cone.isOpen _, h1, fun l a => ?_⟩
  rw [family, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.mul_scaled D l (hf j).1 (hf j).2, hv.avg_smul, map_smul, pow_zero, mul_one, one_mul]
  rfl

variable {h : IsConeExponent 𝒞 γ} {v : Config n → ℂ} {s : Config m → Config q → ℂ}

/-- The order of the averages with a homogeneous factor. -/
lemma family_split_order {𝒰 : Set (Config m)} (h𝒰 : 𝒰 ⊆ 𝒞) (hv : IsAveraged e 𝒞 v) {κ σ : ℝ}
    (hs : IsSplit 𝒞 κ s) (hσ : HasOrder (decayScale q) 𝒰 (e.family h D v) σ) :
    HasOrder (decayScale q) 𝒰
      (e.family h D fun x => s (e.leaving x) (e.staying x) * v x) (σ + κ) := by
  obtain ⟨ν, _, G, T, hG, hT, -, h1⟩ := family_split (D := D) h hv hs
  exact (HasOrder.sum fun j _ => (((hσ.comp_testOp (hT j) h𝒰).map (hG j)).exp_pow_smul κ 0 1)).congr
    fun l _ a => h1 l a

/-- The expansion of the averages with a homogeneous factor. -/
lemma family_split_expansion (hv : IsAveraged e 𝒞 v) {κ τ : ℤ} (hs : IsSplit 𝒞 κ s)
    (hτ : HasExpansionTo (decayScale q) (e.family h D v) τ) :
    HasExpansionTo (decayScale q)
      (e.family h D fun x => s (e.leaving x) (e.staying x) * v x) (τ + κ) := by
  obtain ⟨ν, _, G, T, hG, hT, -, h1⟩ := family_split (D := D) h hv hs
  exact (HasExpansionTo.sum fun j _ => (((hτ.comp_testOp (hT j)).map (hG j)).exp_pow_smul κ 0 1)
    ).congr fun l _ a => h1 l a

end Division

/-! ## The remainder of the Coulomb energy -/

/-- The Coulomb energy of the electrons that leave without its first `H` terms, over the cone. -/
def Molecule.tagRemainder (mol : Molecule) (e : Division n m q) (𝒞 : Set (Config m)) (H : ℕ)
    (x : Config n) : ℝ :=
  {x | e.leaving x ∈ 𝒞}.indicator (fun x => mol.tagEnergy (e.leaving x) (e.staying x) -
    ∑ h ∈ Finset.range H, mol.tagMultipole h (e.leaving x) (pos (e.staying x))) x

/-- The bounds that the averages of a function `u` need: `u` is in `H¹`, and over compact sets of
directions it is `e^{-D|X|}` up to a power of `|X|`. -/
structure IsConeFunction (e : Division n m q) (D : ℝ) (𝒞 : Set (Config m)) (u : Config n → ℂ) :
    Prop where
  memH1 : ∃ g, HasH1Gradient u g
  bound : ∀ K ⊆ 𝒞, IsCompact K → ∃ w > 0, ∃ B C, HasPolynomialBound e D K u w B C

/-- All parts of the Coulomb energy of the electrons that leave are finite sums of products. -/
lemma isSplit_tagMultipole (mol : Molecule) (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) (h : ℕ) :
    IsSplit (q := q) 𝒞 ((-(h + 1) : ℤ) : ℝ) fun X y => (mol.tagMultipole h X (pos y) : ℂ) := by
  have hc := isConeExponent_tagExponent mol q 1 h𝒞 hm
  rcases eq_or_ne h 0 with rfl | hh
  · refine ⟨Unit, inferInstance, fun _ X => ‖X‖⁻¹ *
      (tagExponent mol q 1 X - (3 * (m : ℝ) - 1) / 2), fun _ _ => 1,
      fun _ => ⟨?_, fun l X hX => ?_⟩,
      fun _ => ⟨continuous_const, 1, 0, fun y => by simp⟩, fun X hX y => ?_⟩
    · exact (hc.cone.contDiffOn_norm.inv fun X hX => norm_ne_zero_iff.2 (hc.cone.ne_zero X hX)).mul
        (hc.smooth.sub contDiffOn_const)
    · have h1 := hc.degree l X hX
      simp only [zero_mul, Real.exp_zero, one_smul] at h1
      simp only
      rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le, mul_inv, ← Real.exp_neg]
      simp [mul_assoc]
    · simp only
      rw [tagMultipole_zero one_ne_zero (hc.cone.ne_zero X hX)]
      simp [div_eq_mul_inv]
  · have h1 := IsSplit.tagMultipole (q := q) mol h𝒞 hh
    push_cast
    exact h1

lemma aestronglyMeasurable_tagRemainder (mol : Molecule) (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m)
    (H : ℕ) : AEStronglyMeasurable (mol.tagRemainder e 𝒞 H) volume := by
  have hS : MeasurableSet {x : Config n | e.leaving x ∈ 𝒞} :=
    e.continuous_leaving.measurable h𝒞.isOpen.measurableSet
  refine (aestronglyMeasurable_indicator_iff hS).2 (AEStronglyMeasurable.sub ?_ ?_)
  · have h1 : Measurable fun x : Config n => mol.tagEnergy (e.leaving x) (e.staying x) := by
      have h1 : (fun x : Config n => mol.tagEnergy (e.leaving x) (e.staying x)) =
          fun x => mol.coulombEnergy x - mol.coulombEnergy (e.staying x) := funext fun x => by
        have h1 := coulombEnergy_join mol e (e.leaving x) (e.staying x)
        rw [e.join_leaving_staying] at h1
        rw [h1, add_sub_cancel_left]
      rw [h1]
      exact (measurable_coulombEnergy mol).sub
        ((measurable_coulombEnergy mol).comp e.continuous_staying.measurable)
    exact h1.aestronglyMeasurable
  · refine ContinuousOn.aestronglyMeasurable (continuousOn_finsetSum _ fun h _ => ?_) hS
    obtain ⟨ν, _, f, g, hf, hg, hs⟩ := isSplit_tagMultipole (q := q) mol h𝒞 hm h
    have h1 : ContinuousOn (fun x : Config n => ∑ j, f j (e.leaving x) • g j (e.staying x))
        {x | e.leaving x ∈ 𝒞} := continuousOn_finsetSum _ fun j _ =>
      ((hf j).1.continuousOn.comp e.continuous_leaving.continuousOn fun x hx => hx).smul
        ((hg j).1.comp e.continuous_staying).continuousOn
    refine (Complex.continuous_re.comp_continuousOn h1).congr fun x hx => ?_
    simp only [Function.comp_apply, ← hs _ hx, Complex.ofReal_re]

/-- The size of the remainder. -/
lemma exists_tagRemainder_le (mol : Molecule) (e : Division n m q) (h𝒞 : IsDirectionCone 𝒞)
    {K : Set (Config m)} (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {H : ℕ} (hH : H ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ X ∈ K, ∀ y : Config q,
      |mol.tagRemainder e 𝒞 H (e.join (Real.exp l • X) y)| ≤
        C * Real.exp (-(H * l)) * (1 + ‖y‖) ^ H * mol.singular (Real.exp l • X) y := by
  obtain ⟨C, hC, h1⟩ := exists_tagEnergy_remainder_le (q := q) mol h𝒞 hK hK𝒞 hH
  refine ⟨C, hC, fun l hl X hX y => ?_⟩
  have h2 : e.join (Real.exp l • X) y ∈ {x | e.leaving x ∈ 𝒞} := by
    change e.leaving _ ∈ 𝒞
    rw [e.leaving_join]
    exact h𝒞.smul_mem _ (Real.exp_pos l) X (hK𝒞 hX)
  rw [Molecule.tagRemainder, Set.indicator_of_mem h2, e.leaving_join, e.staying_join]
  exact h1 l hl X hX y

namespace IsConeFunction

variable {u : Config n → ℂ} (hu : IsConeFunction e D 𝒞 u) (h : IsConeExponent 𝒞 γ) (mol : Molecule)

include hu h

/-- The size of the averages with a factor `V`. -/
lemma exists_family_le {K : Set (Config m)} (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) :
    ∃ σ : ℝ, ∃ w > 0, ∀ p : ℕ, ∃ C, 0 ≤ C ∧ ∀ (V : Config n → ℝ) (A l : ℝ),
      AEStronglyMeasurable V volume → 0 ≤ A → 0 ≤ l →
        (∀ X ∈ K, ∀ y, |V (e.join (Real.exp l • X) y)| ≤
          A * (1 + ‖y‖) ^ p * mol.singular (Real.exp l • X) y) →
        ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → DerivBound 1 M a →
          expNorm w (e.average (h.scaled D l a) fun x => V x • u x) ≤
              ENNReal.ofReal (C * A * M * Real.exp (σ * l)) := by
  obtain ⟨g, hg⟩ := hu.memH1
  obtain ⟨w, hw, B, C₀, h1⟩ := hu.bound K hK𝒞 hK
  obtain ⟨Γ, -, h2⟩ := exists_expNorm_average_le mol e h hK hK𝒞 hw
    hg.memLp.aestronglyMeasurable h1
  exact ⟨B + Γ, w / 2, half_pos hw, h2⟩

/-- The averages with a factor `V` decay exponentially. -/
lemma exists_decay {V : Config n → ℝ} (hV : AEStronglyMeasurable V volume)
    (hVb : ∀ K ⊆ 𝒞, IsCompact K → ∃ (A : ℝ) (p : ℕ), 0 ≤ A ∧ ∀ X ∈ K, ∀ y,
      |V (e.join X y)| ≤ A * (1 + ‖y‖) ^ p * mol.singular X y) (b : OpenTest 𝒞) :
    ∃ w > 0, expNorm w (e.average b fun x => V x • u x) < ⊤ := by
  obtain ⟨a, rfl, ha⟩ := h.exists_scaled_eq D b
  obtain ⟨A, p, hA, h1⟩ := hVb _ (h.scaled D 0 a).2.2 (h.scaled D 0 a).isCompact
  obtain ⟨σ, w, hw, h2⟩ := hu.exists_family_le h mol (h.scaled D 0 a).isCompact (h.scaled D 0 a).2.2
  obtain ⟨C, -, h3⟩ := h2 p
  obtain ⟨M, hM⟩ := a.exists_derivBound 1
  refine ⟨w, hw, (h3 V A 0 hV hA le_rfl (fun X hX y => ?_) a M ha hM).trans_lt
    ENNReal.ofReal_lt_top⟩
  simpa using h1 X hX y

include mol in
/-- The averages of `u` exist. -/
lemma isAveraged : e.IsAveraged 𝒞 u := by
  obtain ⟨g, hg⟩ := hu.memH1
  refine ⟨fun b => (e.memLp_average b.isTest hg.memLp).1, fun b => ?_⟩
  have h1 := hu.exists_decay h mol (V := fun _ => 1) aestronglyMeasurable_const
    (fun K _ _ => ⟨1, 0, zero_le_one, fun X _ y => by
      simpa using mol.one_le_singular X y⟩) b
  simpa only [one_smul] using h1

include mol in
/-- The first order of the averages over a compact set of directions. -/
lemma exists_order {K : Set (Config m)} (hK : IsCompact K)
    (hK𝒞 : K ⊆ 𝒞) : ∃ σ : ℝ, HasOrder (decayScale q) K (e.family h D u) σ := by
  obtain ⟨σ, w, hw, h1⟩ := hu.exists_family_le h mol hK hK𝒞
  obtain ⟨C, hC, h2⟩ := h1 0
  refine ⟨σ, fun K' hK' hK'K κ hκ => ⟨1, w, C, hw, hC, fun a M ha hM l hl => ?_⟩⟩
  have h3 := h2 (fun _ => 1) 1 l aestronglyMeasurable_const zero_le_one hl (fun X _ y => by
    simpa using mol.one_le_singular _ y) a M (fun x hx => ha x fun h => hx (hK'K h)) hM
  simp only [one_smul, mul_one] at h3
  refine (Decaying.norm_of_le _ _).trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
  have := hM.nonneg
  gcongr
  linarith

/-- The first order of the averages with the remainder of the Coulomb energy. -/
lemma exists_remainder_order (h𝒞 : IsDirectionCone 𝒞) {K : Set (Config m)} (hK : IsCompact K)
    (hK𝒞 : K ⊆ 𝒞) (hm : 1 ≤ m) : ∃ σ : ℝ, ∀ H : ℕ, H ≠ 0 → HasOrder (decayScale q) K
      (e.family h D fun x => mol.tagRemainder e 𝒞 H x • u x) (σ - H) := by
  obtain ⟨σ, w, hw, h1⟩ := hu.exists_family_le h mol hK hK𝒞
  refine ⟨σ, fun H hH K' hK' hK'K κ hκ => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 H
  obtain ⟨C', hC', h3⟩ := exists_tagRemainder_le mol e h𝒞 hK hK𝒞 hH
  refine ⟨1, w, C * C', hw, by positivity, fun a M ha hM l hl => ?_⟩
  have h4 := h2 (mol.tagRemainder e 𝒞 H) (C' * Real.exp (-(H * l))) l
    (aestronglyMeasurable_tagRemainder mol h𝒞 hm H) (by positivity) hl (h3 l hl) a M
    (fun x hx => ha x fun h => hx (hK'K h)) hM
  refine (Decaying.norm_of_le _ _).trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))
  have hM0 := hM.nonneg
  calc C * (C' * Real.exp (-(H * l))) * M * Real.exp (σ * l)
      = C * C' * M * Real.exp (-(H * l) + σ * l) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith

/-- The terms of the Coulomb energy one by one. -/
lemma remainder_succ (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) (H : ℕ) :
    e.IsAveraged 𝒞 (fun x => mol.tagRemainder e 𝒞 H x • u x) ∧
      ∀ b : OpenTest 𝒞, e.avg (fun x => mol.tagRemainder e 𝒞 H x • u x) b =
        e.avg (fun x => (mol.tagMultipole H (e.leaving x) (pos (e.staying x)) : ℂ) * u x) b +
          e.avg (fun x => mol.tagRemainder e 𝒞 (H + 1) x • u x) b := by
  obtain ⟨g, hg⟩ := hu.memH1
  have h0 := hu.isAveraged h mol
  have h1 : ∀ H, e.IsAveraged 𝒞
      fun x => (mol.tagMultipole H (e.leaving x) (pos (e.staying x)) : ℂ) * u x := fun H => by
    obtain ⟨-, -, -, -, -, -, h2, -⟩ :=
      Division.family_split (D := D) h h0 (isSplit_tagMultipole mol h𝒞 hm H)
    exact h2
  have h2 : ∀ H, ∀ x, e.leaving x ∈ 𝒞 →
      (mol.tagMultipole H (e.leaving x) (pos (e.staying x)) : ℂ) * u x +
        mol.tagRemainder e 𝒞 (H + 1) x • u x = mol.tagRemainder e 𝒞 H x • u x := fun H x hx => by
    have h3 : x ∈ {x | e.leaving x ∈ 𝒞} := hx
    simp only [Molecule.tagRemainder, Set.indicator_of_mem h3, Finset.sum_range_succ,
      ← Complex.real_smul]
    module
  have h3 : e.IsAveraged 𝒞 fun x => mol.tagRemainder e 𝒞 (H + 1) x • u x := by
    refine ⟨fun b => ?_, hu.exists_decay h mol (aestronglyMeasurable_tagRemainder mol h𝒞 hm _)
      fun K hK𝒞 hK => ?_⟩
    · filter_upwards [(e.memLp_average b.isTest (Division.memLp_tagEnergy mol e hg)).1,
        ae_all_iff.2 fun H => (h1 H).integrable b] with y h4 h5
      have h6 : Integrable fun X => ∑ k ∈ Finset.range (H + 1), b X •
          ((mol.tagMultipole k (e.leaving (e.join X y)) (pos (e.staying (e.join X y))) : ℂ) *
            u (e.join X y)) := integrable_finsetSum _ fun k _ => h5 k
      refine (h4.sub h6).congr (ae_of_all _ fun X => ?_)
      simp only [Pi.sub_apply, ← Finset.smul_sum, ← smul_sub, ← Finset.sum_mul]
      refine Division.avg_congr (v := fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x -
        (∑ k ∈ Finset.range (H + 1), (mol.tagMultipole k (e.leaving x) (pos (e.staying x)) : ℂ)) *
          u x) (v' := fun x => mol.tagRemainder e 𝒞 (H + 1) x • u x) (e := e) (fun x hx => ?_) b y X
      have h3 : x ∈ {x | e.leaving x ∈ 𝒞} := hx
      simp only [Molecule.tagRemainder, Set.indicator_of_mem h3, sub_smul, Complex.real_smul,
        Complex.ofReal_sum]
    · obtain ⟨C, hC, h4⟩ := exists_tagRemainder_le mol e h𝒞 hK hK𝒞 H.succ_ne_zero
      refine ⟨C, H + 1, hC, fun X hX y => ?_⟩
      simpa using h4 0 le_rfl X hX y
  obtain ⟨h4, h5⟩ := (h1 H).add h3
  obtain ⟨h6, h7⟩ := h4.congr (h2 H)
  exact ⟨h6, fun b => (h7 b).trans (h5 b)⟩

/-- The averages with the full Coulomb energy. -/
lemma isAveraged_tagEnergy (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) :
    e.IsAveraged 𝒞 (fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x) ∧
      ∀ b : OpenTest 𝒞, e.avg (fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x) b =
        e.avg (fun x => (mol.tagMultipole 0 (e.leaving x) (pos (e.staying x)) : ℂ) * u x) b +
          e.avg (fun x => mol.tagRemainder e 𝒞 1 x • u x) b := by
  obtain ⟨h1, h2⟩ := hu.remainder_succ h mol h𝒞 hm 0
  obtain ⟨h3, h4⟩ := h1.congr
    (v' := fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x) fun x hx => by
      have h3 : x ∈ {x | e.leaving x ∈ 𝒞} := hx
      simp only [Molecule.tagRemainder, Set.indicator_of_mem h3, Finset.range_zero,
        Finset.sum_empty, sub_zero]
  exact ⟨h3, fun b => (h4 b).trans (h2 b)⟩

/-- **The order of the averages with the remainder**, if the order of the averages is known. -/
lemma remainder_order (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) {K : Set (Config m)}
    (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {σ : ℝ}
    (hσ : HasOrder (decayScale q) K (e.family h D u) σ) {H : ℕ} (hH : H ≠ 0) :
    HasOrder (decayScale q) K (e.family h D fun x => mol.tagRemainder e 𝒞 H x • u x)
      (σ - H - 1) := by
  obtain ⟨σ₀, h1⟩ := hu.exists_remainder_order h mol h𝒞 hK hK𝒞 hm
  have h2 : ∀ N H' : ℕ, H ≤ H' → σ₀ - H' - N ≤ σ - H - 1 →
      HasOrder (decayScale q) K (e.family h D fun x => mol.tagRemainder e 𝒞 H' x • u x)
        (σ - H - 1) := by
    intro N
    induction N with
    | zero => exact fun H' hH' h3 => (h1 H' (by omega)).mono (by simpa using h3)
    | succ N ih =>
      intro H' hH' h3
      have h4 := ih (H' + 1) (by omega) (by push_cast at h3 ⊢; linarith)
      have h5 := Division.family_split_order (h := h) hK𝒞 (hu.isAveraged h mol)
        (isSplit_tagMultipole mol h𝒞 hm H') hσ
      refine ((h5.mono ?_).add h4).congr fun l _ a => (hu.remainder_succ h mol h𝒞 hm H').2 _
      have h6 : (H : ℝ) ≤ H' := by exact_mod_cast hH'
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (σ₀ - σ + 1)
  exact h2 N H le_rfl (by linarith)

/-- **The expansion of the averages with the remainder.** -/
lemma remainder_expansion (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) {g : ℕ}
    (hσ : HasOrder (decayScale q) 𝒞 (e.family h D u) g) {τ : ℤ}
    (hτ : HasExpansionTo (decayScale q) (e.family h D u) τ) :
    HasExpansionTo (decayScale q) (e.family h D fun x => mol.tagRemainder e 𝒞 1 x • u x)
      (τ - 2) := by
  have h1 : ∀ N H : ℕ, H ≠ 0 → (g : ℤ) - H - 1 - N ≤ τ - 2 → HasExpansionTo (decayScale q)
      (e.family h D fun x => mol.tagRemainder e 𝒞 H x • u x) (τ - 2) := by
    intro N
    induction N with
    | zero =>
      intro H hH h2
      refine .of_hasOrder fun K hK hK𝒞 => ?_
      have h3 := hu.remainder_order h mol h𝒞 hm hK hK𝒞
        (fun K' h1 h2 => hσ K' h1 (h2.trans hK𝒞)) hH
      refine (h3.mono ?_) K hK subset_rfl
      have h4 : (((g : ℤ) - H - 1 - (0 : ℕ) : ℤ) : ℝ) ≤ ((τ - 2 : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h4 ⊢
      linarith
    | succ N ih =>
      intro H hH h2
      have h4 := ih (H + 1) H.succ_ne_zero (by push_cast at h2 ⊢; linarith)
      have h5 := Division.family_split_expansion (h := h) (hu.isAveraged h mol)
        (isSplit_tagMultipole mol h𝒞 hm H) hτ
      exact ((h5.mono (by omega)).add h4).congr fun l _ a =>
        (hu.remainder_succ h mol h𝒞 hm H).2 _
  exact h1 (g + 2 - τ).toNat 1 one_ne_zero (by omega)

end IsConeFunction

/-! ## The equation of the family -/

/-- The terms of the equation of the family that are smaller by a factor `e^{-l}`, up to powers of
`l`. The function `f` is the source of the equation. -/
def Division.restFamily (mol : Molecule) (e : Division n m q) (h : IsConeExponent 𝒞 γ) (D : ℝ)
    (u f : Config n → ℂ) (l : ℝ) (a : OpenTest 𝒞) : Decaying q :=
  ((1 / 2 : ℂ) * ((Real.exp (((-2 : ℤ) : ℝ) * l) * l ^ 0 : ℝ) : ℂ)) •
      e.family h D u l (h.twistedLaplacian a) +
    ((1 / 2 : ℂ) * ((Real.exp (((-2 : ℤ) : ℝ) * l) * l ^ 1 : ℝ) : ℂ)) •
      e.family h D u l (h.twistedLaplacian₁ a) +
    ((1 / 2 : ℂ) * ((Real.exp (((-2 : ℤ) : ℝ) * l) * l ^ 2 : ℝ) : ℂ)) •
      e.family h D u l (h.twistedLaplacian₂ a) -
    e.family h D (fun x => mol.tagRemainder e 𝒞 1 x • u x) l a + e.family h D f l a

namespace IsConeFunction

variable {u f : Config n → ℂ} {mol : Molecule} {L : ℝ}

/-- **The equation of the family.** -/
theorem family_equation (hu : IsConeFunction e D 𝒞 u) (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m)
    (hD : D ≠ 0) (hs : SolvesWithSource mol (L - 1 / 2 * D ^ 2) u f)
    (hf : e.IsAveraged 𝒞 f) (l : ℝ) (a : OpenTest 𝒞) :
    let h := isConeExponent_tagExponent mol q D h𝒞 hm
    (e.family h D u l a, ((D * Real.exp (-l) : ℝ) : ℂ) •
      e.family h D u l (OpenTest.divergence h.cone a) + e.restFamily mol h D u f l a) ∈
        shiftedGraph mol q L := by
  intro h
  have h0 := hu.isAveraged h mol
  obtain ⟨hT, hT'⟩ := hu.isAveraged_tagEnergy h mol h𝒞 hm
  set c := OpenTest.dilate h.cone l a with hc
  set b := h.scaled D l a with hb
  -- the leading part of the Coulomb energy
  have hM : ContDiffOn ℝ ∞ (fun X : Config m => D * ‖X‖⁻¹ *
      (tagExponent mol q D X - (3 * (m : ℝ) - 1) / 2)) 𝒞 :=
    (contDiffOn_const.mul (h.cone.contDiffOn_norm.inv fun X hX =>
      norm_ne_zero_iff.2 (h.cone.ne_zero X hX))).mul (h.smooth.sub contDiffOn_const)
  have h1 : e.avg (fun x => (mol.tagMultipole 0 (e.leaving x) (pos (e.staying x)) : ℂ) * u x) b =
      e.avg u (OpenTest.mul h.cone.isOpen hM b) := by
    refine congrArg Decaying.of (funext fun y => integral_congr_ae (ae_of_all _ fun X => ?_))
    by_cases hX : X ∈ 𝒞
    · simp only [e.leaving_join, e.staying_join, OpenTest.mul_apply,
        tagMultipole_zero hD (h.cone.ne_zero X hX), ← Complex.real_smul, smul_smul,
        div_eq_mul_inv]
      rw [mul_comm]
    · have h2 : ∀ b : OpenTest 𝒞, b X = 0 := fun b => b.eq_zero X fun h => hX (b.2.2 h)
      simp only [h2, zero_smul]
  -- the equation for the test function
  have h2 := e.mem_shiftedGraph_avg hs h0 hT hf (b := b)
    (b' := D • h.weighted D (OpenTest.divergence h.cone c) +
      (1 / 2 : ℝ) • h.weighted D (h.twistedLaplacian c) + OpenTest.mul h.cone.isOpen hM b)
    fun X => by
      refine Eq.trans ?_ (h.half_laplacian_weight D c X).symm
      simp only [OpenTest.add_apply, OpenTest.smul_apply, OpenTest.mul_apply, hb,
        h.scaled_apply, IsConeExponent.weighted, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
  have h3 : h.weighted D (OpenTest.divergence h.cone c) =
      Real.exp (-l) • h.scaled D l (OpenTest.divergence h.cone a) := by
    rw [hc, OpenTest.divergence_dilate, map_smul]
    rfl
  have h4 : h.weighted D (h.twistedLaplacian c) = Real.exp (-(2 * l)) •
      (h.scaled D l (h.twistedLaplacian a) + l • h.scaled D l (h.twistedLaplacian₁ a) +
        l ^ 2 • h.scaled D l (h.twistedLaplacian₂ a)) := by
    rw [hc, h.twistedLaplacian_dilate, map_smul]
    simp only [map_add, map_smul]
    rfl
  convert h2 using 2
  · rfl
  rw [hT', h1, h3, h4]
  simp only [h0.avg_add, h0.avg_smul, Division.restFamily, Division.family]
  have h5 : Real.exp (((-2 : ℤ) : ℝ) * l) = Real.exp (-(2 * l)) := by
    congr 1
    push_cast
    ring
  rw [h5]
  push_cast
  simp only [pow_zero, pow_one, mul_one]
  module

/-- The order of the smaller terms. -/
lemma rest_order (hu : IsConeFunction e D 𝒞 u) (h : IsConeExponent 𝒞 γ) (h𝒞 : IsDirectionCone 𝒞)
    (hm : 1 ≤ m) {g : ℕ}
    (hf : HasOrder (decayScale q) 𝒞 (e.family h D f) (g - 1)) {K : Set (Config m)} (hK𝒞 : K ⊆ 𝒞)
    (hK : IsCompact K) (σ : ℝ) (hσ : HasOrder (decayScale q) K (e.family h D u) σ) :
    HasOrder (decayScale q) K (e.restFamily mol h D u f) (max (σ - 2) (g - 1)) := by
  have h1 : ∀ (T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞) (j : ℕ), IsTestOp T → HasOrder (decayScale q) K
      (fun l a => ((1 / 2 : ℂ) * ((Real.exp (((-2 : ℤ) : ℝ) * l) * l ^ j : ℝ) : ℂ)) •
        e.family h D u l (T a)) (max (σ - 2) (g - 1)) := fun T j hT =>
    ((hσ.comp_testOp hT hK𝒞).exp_pow_smul _ j _).mono (by
      push_cast
      exact le_max_left _ _)
  have h2 := hu.remainder_order h mol h𝒞 hm hK hK𝒞 hσ one_ne_zero
  have h3 : HasOrder (decayScale q) K (e.family h D f) (g - 1) :=
    fun K' h1 h2 => hf K' h1 (h2.trans hK𝒞)
  refine ((((h1 _ 0 h.isTestOp_twistedLaplacian).add (h1 _ 1 h.isTestOp_twistedLaplacian₁)).add
    (h1 _ 2 h.isTestOp_twistedLaplacian₂)).sub (h2.mono ?_)).add (h3.mono (le_max_right _ _))
  push_cast
  exact le_max_of_le_left (by linarith)

/-- The expansion of the smaller terms. -/
lemma rest_expansion (hu : IsConeFunction e D 𝒞 u) (h : IsConeExponent 𝒞 γ)
    (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) {g : ℕ}
    (hf : ∀ τ, HasExpansionTo (decayScale q) (e.family h D f) τ)
    (hσ : HasOrder (decayScale q) 𝒞 (e.family h D u) g) (τ : ℤ)
    (hτ : HasExpansionTo (decayScale q) (e.family h D u) τ) :
    HasExpansionTo (decayScale q) (e.restFamily mol h D u f) (τ - 2) := by
  have h1 : ∀ (T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞) (j : ℕ), IsTestOp T →
      HasExpansionTo (decayScale q)
      (fun l a => ((1 / 2 : ℂ) * ((Real.exp (((-2 : ℤ) : ℝ) * l) * l ^ j : ℝ) : ℂ)) •
        e.family h D u l (T a)) (τ - 2) := fun T j hT =>
    (hτ.comp_testOp hT).exp_pow_smul _ j _
  exact ((((h1 _ 0 h.isTestOp_twistedLaplacian).add (h1 _ 1 h.isTestOp_twistedLaplacian₁)).add
    (h1 _ 2 h.isTestOp_twistedLaplacian₂)).sub
      (hu.remainder_expansion h mol h𝒞 hm hσ hτ)).add (hf _)

end IsConeFunction

end MolecularGround
