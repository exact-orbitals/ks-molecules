module

public import MolecularGround.Fractional.SectorReducedKinetic
public import MolecularGround.Analysis.DifferenceQuotients

/-!
# Recovering the sector gradients from natural orbital kinetic energy

Finite matrix kinetic energy bounds translations in each particle slot.
A weak limit of difference quotients recovers the sector gradients. Their
summed mass is fixed by the same derivative trace as in the forward direction.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace ReducedKinetic

private lemma split_pair {f u : R3 → ℂ} (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) :
    (∫ x, inner ℂ (u x) (f x)) = (∫ x, (u x).re • f x) - Complex.I * ∫ x, (u x).im • f x := by
  have hi (L : ℂ →L[ℝ] ℝ) := L2Limit.integrable_smul (L.comp_memLp' hu) hf
  rw [← integral_const_mul]
  erw [← integral_sub (hi Complex.reCLM) ((hi Complex.imCLM).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, Complex.real_smul]
  apply Complex.ext <;> simp
  all_goals ring

lemma weak_test_pair {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : HasH1Gradient f g)
    (a : Fin 3) (x : tests) :
    (∫ y, inner ℂ (partialDeriv a x.val y) (f y)) =
      -inner ℂ (J x) ((hf.memLp_gradient a).toLp _) := by
  have he (L : ℂ →L[ℝ] ℝ) : partialDeriv a (fun y => L (x.val y)) =
      fun y => L (partialDeriv a x.val y) :=
    funext fun y => partialDeriv_clm L ((isTest x).smooth.differentiable (by simp) y) a
  have h (L : ℂ →L[ℝ] ℝ) := hf.weak _ ((isTest x).clm L) a
  simp only [he] at h
  have hr := h Complex.reCLM
  have hi := h Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
  have hj : inner ℂ (J x) ((hf.memLp_gradient a).toLp _) =
      ∫ y, inner ℂ (x.val y) (g a y) :=
    inner_eq_integral_of_ae (isTest x).memLp.coeFn_toLp (hf.memLp_gradient a).coeFn_toLp
  rw [hj, split_pair hf.memLp ((isTest x).partialDeriv a).memLp,
    split_pair (hf.memLp_gradient a) (isTest x).memLp, hr, hi]
  ring

end ReducedKinetic

variable {Γ : FockEnsemble} {N T : ℝ} {Y : DensityMatrix ℂ N}

namespace FockEnsemble.Gradient

theorem directionalMass_eq (G : Γ.Gradient) (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    {g : ℕ → Fin 3 → R3 → ℂ} (hg : ∀ i, Y.occupation i ≠ 0 → HasH1Gradient (Y.orbital i) (g i))
    (a : Fin 3) :
    G.directionalMass a = ∑' i, ENNReal.ofReal (Y.occupation i * ∫ x, ‖g i a x‖ ^ 2) := by
  classical
  let w (i : ℕ) : SpatialL2 :=
    if hi : Y.occupation i ≠ 0 then ((hg i hi).memLp_gradient a).toLp _ else 0
  rw [← G.orbital_trace h hΓ a w (fun i hi x => by
    simp only [w, dite_eq_left hi]
    exact ReducedKinetic.weak_test_pair (hg i hi) a x)]
  refine tsum_congr fun i => ?_
  by_cases hi : Y.occupation i ≠ 0
  · simp only [w, dite_eq_left hi, ENNReal.ofReal_mul (Y.occupation_nonneg _),
      integral_norm_sq_eq_norm_toLp ((hg i hi).memLp_gradient a)]
  · simp [not_ne_iff.mp hi]

theorem sum_directionalMass (G : Γ.Gradient) (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hT : Y.HasKineticEnergy T) : ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T) := by
  obtain ⟨g,hg,hs⟩ := hT
  have hp (i : ℕ) (a : Fin 3) : 0 ≤ Y.occupation i * ∫ x, ‖g i a x‖ ^ 2 :=
    mul_nonneg (Y.occupation_nonneg i) (integral_nonneg fun _ => sq_nonneg _)
  have ht : HasSum (fun i => ∑ a, Y.occupation i * ∫ x, ‖g i a x‖ ^ 2) (2 * T) := by
    refine (hs.mul_left 2).congr_fun fun i => ?_
    by_cases hi : Y.occupation i = 0
    · simp [hi]
    rw [integral_finsetSum _ fun a _ => ((hg i hi).memLp_gradient a).integrable_norm_pow
      two_ne_zero, ← Finset.mul_sum]
    ring
  rw [← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => Finset.sum_nonneg
    fun a _ => hp i a) ht.summable]
  simp_rw [G.directionalMass_eq h hΓ hg, fun i => ENNReal.ofReal_sum_of_nonneg
    (s := Finset.univ) (fun a _ => hp i a)]
  exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

end FockEnsemble.Gradient

namespace ReducedKinetic

variable {n : ℕ}

/-- Backward translation on a probe is dual to forward translation of a wave. -/
def difference (d : R3) (u : R3 → ℂ) (x : R3) := u (x - d) - u x

lemma memLp_difference {u : R3 → ℂ} (hu : MemLp u 2 volume) (d : R3) :
    MemLp (difference d u) 2 volume := by
  have hsub : MemLp (fun x => u (x - d)) 2 volume := by
    simpa only [sub_eq_add_neg] using memLp_translate hu (-d)
  exact hsub.sub hu

lemma difference_pair {u f : R3 → ℂ} (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (d : R3) :
    (∫ x, inner ℂ (difference d u x) (f x)) = ∫ x, inner ℂ (u x) (f (x + d) - f x) := by
  have hi {a b : R3 → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
      Integrable (fun x => inner ℂ (a x) (b x)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (ha.toLp _) (hb.toLp _)).congr ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
    rw [hx, hy]
  simp only [difference, inner_sub_left, inner_sub_right]
  have hsub : MemLp (fun x => u (x - d)) 2 volume := by
    simpa only [sub_eq_add_neg] using memLp_translate hu (-d)
  rw [integral_sub (hi hsub hf) (hi hu hf), integral_sub (hi hu (memLp_translate hf d))
    (hi hu hf), ← integral_add_right_eq_self (fun x => inner ℂ (u (x - d)) (f x)) d]
  simp

lemma join_step (j : Fin (n+1)) (a : Fin 3) (t : ℝ) (y : R3) (z : Config n) :
    sectorSlotJoin j (y + step a t,z) =
      sectorSlotJoin j (y,z) + t • EuclideanSpace.single (j,a) (1 : ℝ) := by
  let e := oneLeaves j
  have he : e.join (oneConfig (EuclideanSpace.single a 1)) 0 =
      EuclideanSpace.single (j,a) (1 : ℝ) := by
    let p : Fin 1 × Fin 3 := (0, a)
    let b : Config (n + 1) := EuclideanSpace.single (e (.inl p.1), p.2) 1
    have hb : b = EuclideanSpace.single (j, a) 1 := by simp [b, e, p, oneLeaves_inl]
    rw [← hb, ← e.join_leaving_staying b]
    simp only [b, e.leaving_single_inl, e.staying_single_inl, EuclideanSpace.piLpCongrLeft_single]
    rfl
  unfold sectorSlotJoin step
  rw [← he, map_add, map_smul, ← e.join_smul, ← e.join_add, smul_zero, add_zero]

variable {ι : Type} (b : HilbertBasis ι ℂ SpatialL2)

lemma difference_trace (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N) (d : R3) :
    (∑' i, Γ.rankOneExpectation (difference d (b i))) =
    ∑' l, ENNReal.ofReal (Y.occupation l) *
      ENNReal.ofReal (∫ x, ‖Y.orbital l (x + d) - Y.orbital l x‖ ^ 2) := by
  simp_rw [fun i => h.rankOneExpectation hΓ (memLp_difference (Lp.memLp (b i)) d)]
  rw [tsum_comm]
  refine tsum_congr fun l => ?_
  by_cases hl : Y.occupation l = 0
  · simp [hl]
  have hf := Y.memLp l hl
  have hg := (memLp_translate hf d).sub hf
  let v := hg.toLp _
  have he (i) : (∫ x, inner ℂ (difference d (b i) x) (Y.orbital l x)) = inner ℂ (b i) v :=
    (difference_pair (Lp.memLp (b i)) hf d).trans
      (inner_eq_integral_of_ae Filter.EventuallyEq.rfl hg.coeFn_toLp).symm
  have hs : HasSum (fun i => ‖inner ℂ (b i) v‖ ^ 2)
      (∫ x, ‖Y.orbital l (x + d) - Y.orbital l x‖ ^ 2) := by
    have h0 : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    change HasSum _ (∫ x, ‖((fun x => Y.orbital l (x + d)) - Y.orbital l) x‖ ^ 2)
    rw [integral_norm_sq_eq_norm_toLp hg, ← h0]
    refine (Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)).congr_fun fun i => ?_
    change _ = (inner ℂ v (b i) * inner ℂ (b i) v).re
    rw [← inner_conj_symm v (b i), mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable,
    hs.tsum_eq]

lemma difference_trace_le (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hT : Y.HasKineticEnergy T) (a : Fin 3) (t : ℝ) :
    (∑' i, Γ.rankOneExpectation (difference (step a t) (b i))) ≤
      ENNReal.ofReal (2 * T * t ^ 2) := by
  obtain ⟨g, hg, hs⟩ := hT
  have ht := (hs.mul_left 2).mul_right (t ^ 2)
  rw [difference_trace b h hΓ, ← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ ht.summable]
  · refine tsum_le_tsum fun i => ?_
    rw [← ENNReal.ofReal_mul (Y.occupation_nonneg i)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hi : Y.occupation i = 0
    · simp [hi]
    have h1 := (hg i hi).integral_sq_sub_le a t
    rw [integral_finsetSum _ fun a _ => ((hg i hi).memLp_gradient a).integrable_norm_pow
      two_ne_zero]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun a => ∫ x, ‖g i a x‖ ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)) (sq_nonneg _)))
      (Y.occupation_nonneg i)).trans_eq ?_
    ring
  · intro i
    have hu := Y.occupation_nonneg i
    have hp : 0 ≤ ∫ x, ∑ a, ‖g i a x‖ ^ 2 :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity

lemma single_slot_le (Γ : FockEnsemble) (k : ℕ) (σ : Spins (n+1)) (j : Fin (n+1))
    {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal
      (∫ z, ‖sliceOverlap u j ((Γ.vector k).wave (n+1) σ) z‖ ^ 2) ≤ Γ.rankOneExpectation u := by
  unfold FockEnsemble.rankOneExpectation
  refine le_trans ?_ (le_tsum _ k)
  refine mul_le_mul_right (le_trans ?_ (le_tsum _ (n+1))) _
  rw [sectorProbe_eq_sliceOverlap hu ((Γ.vector k).memLp (n+1)), Complex.ofReal_re]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg
    fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun τ => ∫ z, ‖sliceOverlap u j ((Γ.vector k).wave (n+1) τ) z‖ ^ 2) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (Finset.mem_univ σ)

lemma difference_slot_le (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hT : Y.HasKineticEnergy T) (k : ℕ) (σ : Spins (n+1)) (j : Fin (n+1)) (a : Fin 3) (t : ℝ) :
    (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (∫ x,
      ‖(Γ.vector k).wave (n+1) σ (x + t • EuclideanSpace.single (j,a) (1 : ℝ)) -
        (Γ.vector k).wave (n+1) σ x‖ ^ 2) ≤ ENNReal.ofReal (2 * T * t ^ 2) := by
  obtain ⟨κ,c,-⟩ := exists_hilbertBasis ℂ SpatialL2
  have : Countable κ := ReducedProbe.basis_countable c
  let f := (Γ.vector k).wave (n+1) σ
  have hf := (Γ.vector k).memLp (n+1) σ
  let d := t • EuclideanSpace.single (j,a) (1 : ℝ)
  let g : Config (n+1) → ℂ := fun x => f (x + d) - f x
  have hg : MemLp g 2 volume := (memLp_translate hf d).sub hf
  change (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) ≤ _
  rw [← sliceOverlap_trace c hg j, ← ENNReal.tsum_mul_left]
  refine le_trans (tsum_le_tsum fun i => ?_) (difference_trace_le c h hΓ hT a t)
  have he : (∫ z, ‖sliceOverlap (c i) j g z‖ ^ 2) =
      ∫ z, ‖sliceOverlap (difference (step a t) (c i)) j f z‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_memLp_slice hf j] with z hz
    have hm := difference_pair (Lp.memLp (c i)) hz (step a t)
    simp only [join_step] at hm
    exact congrArg (fun w : ℂ => ‖w‖ ^ 2) hm.symm
  rw [he]
  exact single_slot_le Γ k σ j (memLp_difference (Lp.memLp (c i)) _)

lemma difference_bound (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hT : Y.HasKineticEnergy T) (k : ℕ) (hk : Γ.weight k ≠ 0)
    (σ : Spins n) (p : Fin n × Fin 3) (t : ℝ) :
    (∫ x, ‖(Γ.vector k).wave n σ (x + t • EuclideanSpace.single p (1 : ℝ)) -
      (Γ.vector k).wave n σ x‖ ^ 2) ≤ 2 * T / Γ.weight k * t ^ 2 := by
  cases n with
  | zero => exact Fin.elim0 p.1
  | succ n =>
    have hw : 0 < (Γ.weight k : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hk)
    have ht : 0 ≤ T := by
      obtain ⟨g,-,hs⟩ := hT
      exact hs.nonneg fun i => mul_nonneg (Y.occupation_nonneg i)
        (mul_nonneg (by norm_num) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _))
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (difference_slot_le h hΓ hT k σ p.1 p.2 t)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal
      (integral_nonneg fun _ => sq_nonneg _), ENNReal.toReal_ofReal (by positivity)] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
    exact hle

section Quotients

variable {α : Type} [Fintype α] [DecidableEq α] {f : EuclideanSpace ℝ α → ℂ}

private def shift (p : α) (t : ℝ) := t • EuclideanSpace.single p (1 : ℝ)

private lemma quotient_limit (hf : MemLp f 2 volume) (b : α)
    {ξ : EuclideanSpace ℝ α → ℝ} (hξ : IsTest ξ) (q : ℂ) :
    Tendsto (fun t : ℝ => ∫ x, t⁻¹ * (ξ x * ⟪f (x + shift b t) - f x, q⟫_ℝ)) (𝓝[>] 0)
      (𝓝 (-⟪∫ x, partialDeriv b ξ x • f x, q⟫_ℝ)) := by
  obtain ⟨χ, hχ, -, -, V, -, hV, hχ1⟩ := exists_cutoff_eq_one isOpen_univ
    (hξ.compact.isCompact.cthickening (r := 1)) (Set.subset_univ _)
  have i1 : ∀ {w : EuclideanSpace ℝ α → ℂ} {η : EuclideanSpace ℝ α → ℝ},
      MemLp w 2 volume → IsTest η → Integrable (fun x => η x * ⟪w x, q⟫_ℝ) ∧
        ∫ x, η x * ⟪w x, q⟫_ℝ = ⟪∫ x, η x • w x, q⟫_ℝ := by
    intro w η hw hη
    have hi := hη.integrable_smul hw
    have h2 := integral_inner (𝕜 := ℝ) hi q
    have h3 := hi.inner_const (𝕜 := ℝ) q
    simp only [real_inner_comm q, real_inner_smul_right] at h2 h3 ⊢
    exact ⟨h3,h2⟩
  obtain ⟨C, hC⟩ := hξ.smooth.lipschitzWith_of_hasCompactSupport hξ.compact (by simp)
  have h1 := hC.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (i1 hf hχ).1
    (-EuclideanSpace.single b (1 : ℝ))
  have h2 : ∀ x, χ x = 1 ∨ ξ x = 0 ∧ partialDeriv b ξ x = 0 := fun x => by
    by_cases hx : x ∈ tsupport ξ
    · exact .inl (hχ1 x (hV (Metric.self_subset_cthickening _ hx)))
    · exact .inr ⟨image_eq_zero_of_notMem_tsupport hx,
        image_eq_zero_of_notMem_tsupport fun h3 => hx (tsupport_partialDeriv ξ b h3)⟩
  have h3 : ∫ x, lineDeriv ℝ ξ x (-EuclideanSpace.single b (1 : ℝ)) * (χ x * ⟪f x, q⟫_ℝ) =
      -⟪∫ x, partialDeriv b ξ x • f x, q⟫_ℝ := by
    rw [← (i1 hf (hξ.partialDeriv b)).2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [(hξ.smooth.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    rcases h2 x with h3 | h3
    · rw [h3, one_mul, neg_mul]; rfl
    · rw [show fderiv ℝ ξ x (EuclideanSpace.single b 1) = 0 from h3.2, h3.2]; simp
  rw [h3] at h1
  refine h1.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h4 := i1 hf (hξ.translate (-shift b t))
  have h5 : ∀ x, ξ (x + shift b t + -shift b t) * ⟪f (x + shift b t), q⟫_ℝ =
      ξ x * ⟪f (x + shift b t), q⟫_ℝ := fun x => by rw [add_neg_cancel_right]
  have h6 : Integrable fun x => ξ x * ⟪f (x + shift b t), q⟫_ℝ :=
    (h4.1.comp_add_right (shift b t)).congr (ae_of_all _ h5)
  have h7 : ∫ x, ξ x * ⟪f (x + shift b t), q⟫_ℝ = ∫ x, ξ (x + -shift b t) * ⟪f x, q⟫_ℝ := by
    rw [← integral_add_right_eq_self (fun x => ξ (x + -shift b t) * ⟪f x, q⟫_ℝ) (shift b t)]
    exact integral_congr_ae (ae_of_all _ fun x => (h5 x).symm)
  rw [integral_const_mul]
  simp only [inner_sub_left, mul_sub]
  rw [integral_sub h6 (i1 hf hξ).1, h7, ← integral_sub h4.1 (i1 hf hξ).1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h8 : x + t • -EuclideanSpace.single b (1 : ℝ) = x + -shift b t := by simp [shift]
  simp only [h8, smul_eq_mul]
  by_cases hx : x ∈ Metric.cthickening 1 (tsupport ξ)
  · rw [hχ1 x (hV hx)]
    ring
  · have h9 : ξ (x + -shift b t) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx
      (Metric.mem_cthickening_of_dist_le _ _ _ _ h (by
        simp [shift, norm_smul, abs_of_pos ht.1, ht.2]))
    have h10 : ξ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (Metric.self_subset_cthickening _ h)
    simp [h9, h10]

lemma gradient_of_difference_bound (hf : MemLp f 2 volume) {C : ℝ}
    (h : ∀ (p : α) (t : ℝ), (∫ x, ‖f (x + t • EuclideanSpace.single p (1 : ℝ)) - f x‖ ^ 2) ≤
      C * t ^ 2) : ∃ g, HasH1Gradient f g := by
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos : ∀ n, 0 < τ n := fun n => by unfold τ; positivity
  have ht : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hpos⟩
  let v (p : α) (n : ℕ) (x : EuclideanSpace ℝ α) :=
    (τ n)⁻¹ • (f (x + shift p (τ n)) - f x)
  have hv (p n) : MemLp (v p n) 2 volume :=
    ((memLp_translate hf (shift p (τ n))).sub hf).const_smul (τ n)⁻¹
  obtain ⟨φ,G,hφ,hG,hw,-⟩ := exists_weakLimit (𝕜 := ℝ) hv (C := √C) fun p n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [toReal_eLpNorm_sq (hv p n)]
    simp only [v, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (hpos n).le]
    rw [integral_const_mul, inv_pow, inv_mul_le_iff₀ (pow_pos (hpos n) 2), mul_comm]
    exact h p (τ n)
  refine ⟨G, hf, hG, fun ξ hξ p => ext_inner_right ℝ fun q => ?_⟩
  have h1 := ((quotient_limit hf p hξ q).comp ht).comp hφ.tendsto_atTop
  have h2 := hw p ξ q hξ.memLp
  have he : (∫ x, ⟪G p x, ξ x • q⟫_ℝ) = ⟪∫ x, ξ x • G p x, q⟫_ℝ := by
    simpa only [real_inner_comm q, real_inner_smul_right] using
      integral_inner (𝕜 := ℝ) (hξ.integrable_smul (hG p)) q
  simp only [RCLike.ofReal_real_eq_id, id, he] at h2
  rw [inner_neg_left, ← neg_eq_iff_eq_neg]
  symm
  refine tendsto_nhds_unique h2 (h1.congr fun k => ?_)
  simp only [v, Function.comp_apply, real_inner_smul_left, real_inner_smul_right]
  simp only [mul_left_comm]
end Quotients

end ReducedKinetic

namespace FockEnsemble.IsNaturalMatrix

/-- Finite orbital kinetic energy forces every positive-weight wave to have
sector gradients. Their total directional mass is twice the kinetic energy. -/
theorem exists_gradient (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hT : Y.HasKineticEnergy T) :
    ∃ G : Γ.Gradient, ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T) := by
  choose! D hD using fun k (hk : Γ.weight k ≠ 0) n (σ : Spins n) =>
    ReducedKinetic.gradient_of_difference_bound ((Γ.vector k).memLp n σ)
      (ReducedKinetic.difference_bound h hΓ hT k hk σ)
  let G : Γ.Gradient := ⟨D,hD⟩
  exact ⟨G,G.sum_directionalMass h hΓ hT⟩

theorem hasKineticEnergy_iff (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N) :
    Y.HasKineticEnergy T ↔ 0 ≤ T ∧
      ∃ G : Γ.Gradient, ∑ a, G.directionalMass a = ENNReal.ofReal (2 * T) := by
  constructor
  · intro hT
    refine ⟨?_, h.exists_gradient hΓ hT⟩
    obtain ⟨g,-,hs⟩ := hT
    exact hs.nonneg fun i => mul_nonneg (Y.occupation_nonneg i)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _))
  · rintro ⟨ht,G,he⟩
    have hf (a) : G.directionalMass a ≠ ∞ := ne_top_of_le_ne_top
      (he ▸ ENNReal.ofReal_ne_top : ∑ a, G.directionalMass a ≠ ∞)
      (Finset.single_le_sum (f := G.directionalMass) (fun _ _ => bot_le) (Finset.mem_univ a))
    have hK := G.hasKineticEnergy h hΓ hf
    rwa [← ENNReal.toReal_sum (fun a _ => hf a), he, ENNReal.toReal_ofReal (by positivity),
      ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul] at hK

end FockEnsemble.IsNaturalMatrix
end MolecularGround.Fractional
