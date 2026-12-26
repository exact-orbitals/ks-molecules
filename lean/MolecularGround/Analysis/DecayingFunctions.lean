module

public import MolecularGround.Analysis.LevelOperators
public import MolecularGround.Analysis.OneElectronLevelsCore
public import MolecularGround.Analysis.WeightedOperator

/-!
# The reduced inverse on functions that decay

The continuous functions with some exponential weight form a vector space. Multiplication by
polynomials, the projection `P` to a level `b < 0` and the reduced inverse `S` of `h - b` are linear
maps of this space. The equation `(h - b) u = g` is one linear equation, `u - P u = P g + S g`
(`exists_isReducedPair`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b : ℝ}

/-- The continuous functions with some exponential weight. -/
def expDecaying : Submodule ℂ (R3 → ℂ) where
  carrier := {f | Continuous f ∧ ∃ t > 0, HasWeight t f}
  zero_mem' := ⟨continuous_zero, 1, one_pos, hasWeight_zero⟩
  add_mem' := by
    rintro f g ⟨hf, t, ht, hft⟩ ⟨hg, t', ht', hgt⟩
    exact ⟨hf.add hg, min t t', lt_min ht ht',
      (hft.mono (min_le_left _ _)).add (hgt.mono (min_le_right _ _))⟩
  smul_mem' := by
    rintro c f ⟨hf, t, ht, hft⟩
    exact ⟨hf.const_smul c, t, ht, hft.const_smul c⟩

/-- The continuous functions with all weights that the eigenfunctions of the level `b` have. -/
def fastDecaying (b : ℝ) : Submodule ℂ (R3 → ℂ) where
  carrier := {f | Continuous f ∧ ∀ t < √(-2 * b), HasWeight t f}
  zero_mem' := ⟨continuous_zero, fun _ _ => hasWeight_zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, fun t ht => (hf.2 t ht).add (hg.2 t ht)⟩
  smul_mem' := fun c _ hf => ⟨hf.1.const_smul c, fun t ht => (hf.2 t ht).const_smul c⟩

theorem fastDecaying_le (hb : b < 0) : fastDecaying b ≤ expDecaying := fun f hf => by
  have h : 0 < √(-2 * b) := Real.sqrt_pos.2 (by linarith)
  exact ⟨hf.1, _, half_pos h, hf.2 _ (half_lt_self h)⟩

theorem mem_expDecaying_weight (hb : b < 0) {f : R3 → ℂ} (hf : f ∈ expDecaying) :
    ∃ t > 0, t < √(-2 * b) ∧ HasWeight t f := by
  obtain ⟨-, t, ht, hft⟩ := hf
  have h : 0 < √(-2 * b) := Real.sqrt_pos.2 (by linarith)
  exact ⟨min t (√(-2 * b) / 2), lt_min ht (half_pos h),
    (min_le_right _ _).trans_lt (half_lt_self h), hft.mono (min_le_left _ _)⟩

theorem memLp_of_mem_expDecaying {f : R3 → ℂ} (hf : f ∈ expDecaying) : MemLp f 2 volume := by
  obtain ⟨-, t, ht, hft⟩ := hf
  exact hft.memLp ht.le

/-- Multiplication by a polynomial. -/
def mulPolynomial (p : MvPolynomial (Fin 3) ℂ) : expDecaying →ₗ[ℂ] expDecaying where
  toFun f := ⟨fun y => evalAt p y • f.1 y, (continuous_evalAt p).smul f.2.1, by
    obtain ⟨-, t, ht, hft⟩ := f.2
    obtain ⟨M, hM⟩ := exists_mulPolynomial (half_lt_self ht) p
    exact ⟨t / 2, half_pos ht, (hM _ hft).1⟩⟩
  map_add' f g := Subtype.ext (funext fun y => smul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun y => mul_left_comm _ _ _)

theorem mulPolynomial_mem (p : MvPolynomial (Fin 3) ℂ) {f : expDecaying}
    (hf : f.1 ∈ fastDecaying b) : (mulPolynomial p f).1 ∈ fastDecaying b := by
  refine ⟨(continuous_evalAt p).smul hf.1, fun t ht => ?_⟩
  obtain ⟨t', h1, h2⟩ := exists_between ht
  obtain ⟨M, hM⟩ := exists_mulPolynomial h1 p
  exact (hM _ (hf.2 t' h2)).1

theorem IsInLevel.mem_fastDecaying (hO : OneElectronLevels) (hb : b < 0) {u : R3 → ℂ}
    (hu : IsInLevel mol b u) : u ∈ fastDecaying b :=
  ⟨(isInLevel_iff.1 hu).1, fun _ ht => hu.hasWeight hO hb ht⟩

theorem isWeakSolution_level {u : R3 → ℂ} (hu : IsInLevel mol b u) :
    IsWeakSolution mol b u fun _ => 0 := by
  obtain ⟨-, h2, h3⟩ := isInLevel_iff.1 hu
  rw [← toWeighted_zero (t := 0)] at h3
  exact (solves_toWeighted_iff le_rfl h2 hasWeight_zero).1 h3

theorem isInLevel_of_isWeakSolution {u : R3 → ℂ} (hc : Continuous u) (hu : MemLp u 2 volume)
    (h : IsWeakSolution mol b u fun _ => 0) : IsInLevel mol b u := by
  refine isInLevel_iff.2 ⟨hc, hasWeight_zero_iff.2 hu, ?_⟩
  rw [← toWeighted_zero (t := 0)]
  exact (solves_toWeighted_iff le_rfl (hasWeight_zero_iff.2 hu) hasWeight_zero).2 h

theorem IsWeakSolution.add_smul {u u' g g' : expDecaying} (c : ℂ)
    (h : IsWeakSolution mol b u.1 g.1) (h' : IsWeakSolution mol b u'.1 g'.1) :
    IsWeakSolution mol b (u + c • u').1 (g + c • g').1 := by
  have hL : ∀ f : expDecaying, MemLp f.1 2 volume := fun f => memLp_of_mem_expDecaying f.2
  rw [isWeakSolution_iff (hL _) (hL _)] at h h' ⊢
  intro η hη
  have h0 : MemLp (fun y => mol.oneElectron η y - b * η y) 2 volume := by
    simpa [sub_eq_add_neg] using hη.memLp_oneElectron mol (-b)
  let T : (R3 → ℝ) → (R3 → ℂ) → ℂ := fun w f => ∫ y, w y • f y
  have h1 : ∀ w, MemLp w 2 volume → ∀ f f' : expDecaying,
      T w (f + c • f').1 = T w f.1 + c • T w f'.1 := fun w hw f f' => by
    have h2 : ∀ f : expDecaying, Integrable (fun y => w y • f.1 y) volume := fun f =>
      L2Limit.integrable_smul hw (hL f)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      ((integral_add (h2 f) ((h2 f').smul c)).trans (congrArg _ (integral_smul c _)))
    change w y • (f.1 y + c • f'.1 y) = w y • f.1 y + c • w y • f'.1 y
    rw [smul_add, smul_comm c]
  exact (h1 _ h0 u u').trans (Eq.trans (congrArg₂ (fun x y => x + c • y) (h η hη) (h' η hη))
    (h1 _ hη.memLp g g').symm)

theorem IsWeakSolution.sub {u u' g g' : expDecaying} (h : IsWeakSolution mol b u.1 g.1)
    (h' : IsWeakSolution mol b u'.1 g'.1) : IsWeakSolution mol b (u - u').1 (g - g').1 := by
  simpa [sub_eq_add_neg] using h.add_smul (-1) h'

/-- A weak solution that is orthogonal to the level is determined by the right side. -/
theorem eq_zero_of_orthogonal {u : R3 → ℂ} (hu : IsInLevel mol b u)
    (h : ∫ y, inner ℂ (u y) (u y) = 0) : u = 0 := by
  have h0 := (isInLevel_iff.1 hu)
  have h1 := inner_toWeighted (t := 0) (u := u) (v := u) (by rw [neg_zero]; exact h0.2.1) h0.2.1
  rw [h, neg_zero, inner_self_eq_zero, ← toWeighted_zero (t := 0)] at h1
  exact (h0.1.ae_eq_iff_eq volume continuous_zero).1
    (ae_eq_of_toWeighted_eq h0.2.1 hasWeight_zero h1)

theorem integrable_inner {f g : R3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun y => inner ℂ (f y) (g y) :=
  (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.prodMk hg.coeFn_toLp).fun_comp fun z : ℂ × ℂ => inner ℂ z.1 z.2)

/-- The right side of an equation at a level is orthogonal to the level. -/
theorem IsWeakSolution.orthogonal {u g : R3 → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (h : IsWeakSolution mol b u g) {w : R3 → ℂ} (hw : IsInLevel mol b w) :
    ∫ y, inner ℂ (w y) (g y) = 0 := by
  rcases hw with rfl | hw
  · simp
  obtain ⟨c₀, -, hc₀⟩ := exists_isShiftedInverse mol
  have hB := (hc₀ c₀ le_rfl).choose_spec
  have h1 := hB.isPositive.1 ((b + c₀ : ℝ) • hw.memLp.toLp w)
    (hg.toLp g + ((b : ℂ) + c₀) • hu.toLp u)
  change inner ℂ ((hc₀ c₀ le_rfl).choose _) _ = inner ℂ _ ((hc₀ c₀ le_rfl).choose _) at h1
  rw [hw.shiftedInverse_eq hB, hB.eq_of_isWeakSolution hu hg h, inner_add_right, inner_smul_right,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal] at h1
  push_cast at h1
  rw [← add_eq_right.1 h1, inner_eq_integral_of_ae hw.memLp.coeFn_toLp hg.coeFn_toLp]

/-- `P` is the projection to the level `b`, of finite rank, `S` is the reduced inverse of `h - b`,
and `(h - b) u = g` is the linear equation `u - P u = P g + S g`. -/
structure IsReducedPair (mol : Molecule) (b : ℝ) (P S : expDecaying →ₗ[ℂ] expDecaying) : Prop where
  idem : ∀ f, P (P f) = P f
  inverse_projection : ∀ f, S (P f) = 0
  projection_inverse : ∀ f, P (S f) = 0
  isInLevel : ∀ f, IsInLevel mol b (P f).1
  finiteRank : ∃ (n : ℕ) (a : Fin n → expDecaying) (l : Fin n → expDecaying →ₗ[ℂ] ℂ),
    ∀ f, P f = ∑ i, l i f • a i
  isWeakSolution_iff : ∀ u g : expDecaying, IsWeakSolution mol b u.1 g.1 ↔ u - P u = P g + S g
  mem_fastDecaying : ∀ f : expDecaying, f.1 ∈ fastDecaying b → (S f).1 ∈ fastDecaying b

/-- **The reduced inverse on functions that decay.** -/
theorem exists_isReducedPair (hO : OneElectronLevels) (hR : ReducedInverse) (mol : Molecule)
    (hb : b < 0) : ∃ P S : expDecaying →ₗ[ℂ] expDecaying, IsReducedPair mol b P S := by
  obtain ⟨n, a, ha, hab, hspan⟩ := exists_level_basis hO mol hb
  have haV : ∀ i, a i ∈ expDecaying := fun i => fastDecaying_le hb ((ha i).mem_fastDecaying hO hb)
  have hL2 : ∀ f : expDecaying, MemLp f.1 2 volume := fun f => memLp_of_mem_expDecaying f.2
  have hint : ∀ i, ∀ f : expDecaying, Integrable fun y => inner ℂ (a i y) (f.1 y) := fun i f =>
    integrable_inner (ha i).memLp (hL2 f)
  let l : Fin n → expDecaying →ₗ[ℂ] ℂ := fun i =>
    { toFun := fun f => ∫ y, inner ℂ (a i y) (f.1 y)
      map_add' := fun f g => by
        rw [← integral_add (hint i f) (hint i g)]
        exact integral_congr_ae (ae_of_all _ fun y => inner_add_right _ _ _)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => inner_smul_right _ _ _) }
  let a' : Fin n → expDecaying := fun i => ⟨a i, haV i⟩
  let P : expDecaying →ₗ[ℂ] expDecaying := ∑ i, (l i).smulRight (a' i)
  have hP : ∀ f, P f = ∑ i, l i f • a' i := fun f => by simp [P]
  have hPin : ∀ f, IsInLevel mol b (P f).1 := fun f => by
    rw [hP, Submodule.coe_sum]
    exact Submodule.sum_mem (levelFunctions mol b) fun i _ =>
      Submodule.smul_mem _ _ (mem_levelFunctions.2 (ha i))
  have hPP : ∀ f, P (P f) = P f := fun f => by
    refine Subtype.ext ?_
    rw [hP (P f), Submodule.coe_sum]
    refine Eq.trans ?_ (hspan _ (hPin f)).symm
    funext y
    simp [l, a']
  have hl : ∀ i f, l i (f - P f) = 0 := fun i f => by
    have h1 : ∀ j, l i (a' j) = if i = j then 1 else 0 := fun j => hab i j
    rw [map_sub, hP, map_sum]
    simp [h1]
  have hP0 : ∀ f, (∀ i, l i f = 0) → P f = 0 := fun f hf => by
    rw [hP]
    exact Finset.sum_eq_zero fun i _ => by rw [hf i, zero_smul]
  have horth : ∀ f, P f = 0 → ∀ u, IsInLevel mol b u → ∫ y, inner ℂ (u y) (f.1 y) = 0 :=
    fun f hf u hu => by
      have h1 : ∀ i, l i f = 0 := fun i => by simpa [hf] using hl i f
      rw [hspan u hu]
      have h2 : ∀ y, inner ℂ (∑ i, (∫ y, inner ℂ (a i y) (u y)) • a i y) (f.1 y) =
          ∑ i, starRingEnd ℂ (∫ y, inner ℂ (a i y) (u y)) * inner ℂ (a i y) (f.1 y) := fun y => by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ => inner_smul_left _ _ _
      simp only [h2]
      rw [integral_finsetSum _ fun i _ => (hint i f).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      exact mul_eq_zero_of_right _ (h1 i)
  have hPg : ∀ u g : expDecaying, IsWeakSolution mol b u.1 g.1 → P g = 0 := fun u g h =>
    hP0 g fun i => h.orthogonal (hL2 u) (hL2 g) (ha i)
  -- the solution that is orthogonal to the level
  have hex : ∀ (f : expDecaying) (t : ℝ), 0 < t → t < √(-2 * b) → HasWeight t f.1 →
      ∃ v : expDecaying, IsWeakSolution mol b v.1 (f - P f).1 ∧ P v = 0 ∧ HasWeight t v.1 :=
    fun f t ht htb hf => by
      obtain ⟨C, hC⟩ := hR mol b t hb ht.le htb
      have h1 : HasWeight t (f - P f).1 := by
        have h2 := hf.add (((hPin f).hasWeight hO hb htb).const_smul (-1))
        refine h2.congr (ae_of_all _ fun y => ?_)
        change f.1 y + -1 * (P f).1 y = f.1 y - (P f).1 y
        ring
      obtain ⟨v, hv, hv2, hveq, hvo, -⟩ := hC _ h1 fun u hu =>
        horth _ (hP0 _ fun i => hl i f) u (Or.inr hu)
      have hvL : MemLp v 2 volume := HasWeight.memLp hv2.1 ht.le
      refine ⟨⟨v, hv, t, ht, hv2.1⟩, (isWeakSolution_iff hvL (hL2 _)).2 hveq,
        hP0 _ fun i => ?_, hv2.1⟩
      rcases ha i with h | h
      · simp [l, h]
      · exact hvo _ h
  have huniq : ∀ (g : expDecaying) (v v' : expDecaying), IsWeakSolution mol b v.1 g.1 →
      IsWeakSolution mol b v'.1 g.1 → P v = 0 → P v' = 0 → v = v' := fun g v v' h h' h0 h0' => by
    have h1 := h.sub h'
    rw [sub_self] at h1
    have h2 := isInLevel_of_isWeakSolution (v - v').2.1 (hL2 (v - v')) h1
    refine sub_eq_zero.1 (Subtype.ext (eq_zero_of_orthogonal h2 (horth _ ?_ _ h2)))
    rw [map_sub, h0, h0', sub_zero]
  have hex' : ∀ f : expDecaying, ∃ v : expDecaying,
      IsWeakSolution mol b v.1 (f - P f).1 ∧ P v = 0 := fun f => by
      obtain ⟨t, ht, htb, hf⟩ := mem_expDecaying_weight hb f.2
      obtain ⟨v, h1, h2, -⟩ := hex f t ht htb hf
      exact ⟨v, h1, h2⟩
  choose S hS hS0 using hex'
  have hSu : ∀ f v : expDecaying, IsWeakSolution mol b v.1 (f - P f).1 → P v = 0 → S f = v :=
    fun f v h h0 => huniq _ _ _ (hS f) h (hS0 f) h0
  let S' : expDecaying →ₗ[ℂ] expDecaying :=
    { toFun := S
      map_add' := fun f f' => hSu _ _ (by
        have h := (hS f).add_smul 1 (hS f')
        rw [one_smul, one_smul] at h
        rwa [map_add, add_sub_add_comm]) (by rw [map_add, hS0, hS0, add_zero])
      map_smul' := fun c f => hSu _ _ (by
        have h := (isWeakSolution_level (Or.inl rfl) : IsWeakSolution mol b (0 : expDecaying).1 _)
        have h := IsWeakSolution.add_smul (g := 0) c h (hS f)
        rw [zero_add, zero_add] at h
        rwa [map_smul, ← smul_sub]) (by rw [RingHom.id_apply, map_smul, hS0, smul_zero]) }
  have hlev : ∀ f, IsWeakSolution mol b (P f).1 (0 : expDecaying).1 := fun f =>
    isWeakSolution_level (hPin f)
  refine ⟨P, S', hPP, fun f => ?_, hS0, hPin, ⟨n, a', l, hP⟩,
    fun u g => ⟨fun h => ?_, fun h => ?_⟩, fun f hf => ⟨(S f).2.1, fun t ht => ?_⟩⟩
  · exact hSu _ _ (by rw [hPP, sub_self]; exact isWeakSolution_level (Or.inl rfl)) (map_zero P)
  · have h1 := h.sub (hlev u)
    rw [sub_zero] at h1
    have h0 := hPg u g h
    rw [h0, zero_add]
    exact (hSu g _ (by rwa [h0, sub_zero]) (by rw [map_sub, hPP, sub_self])).symm
  · have h0 : P g = 0 := by
      have h1 := congrArg P h
      rwa [map_sub, map_add, hPP, sub_self, hPP, show P (S' g) = 0 from hS0 g, add_zero, eq_comm]
        at h1
    rw [h0, zero_add, sub_eq_iff_eq_add'] at h
    have h1 := (hlev u).add_smul 1 (hS g)
    rw [one_smul, one_smul, zero_add, h0, sub_zero] at h1
    rw [h]
    exact h1
  · obtain ⟨t', h1, h2⟩ := exists_between (max_lt ht (Real.sqrt_pos.2 (by linarith : 0 < -2 * b)))
    obtain ⟨v, hv, hv0, hvt⟩ := hex f t' ((le_max_right _ _).trans_lt h1) h2 (hf.2 t' h2)
    change HasWeight t (S f).1
    rw [hSu f v hv hv0]
    exact hvt.mono ((le_max_left _ _).trans h1.le)

end MolecularGround
