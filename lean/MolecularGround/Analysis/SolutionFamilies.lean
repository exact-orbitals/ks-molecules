module

public import MolecularGround.Analysis.GoodDirections

/-!
# The two families of formal solutions

A formal solution of a group of tags and the formal solutions of a single tag are families in the
sense of `IsSolutionFamily`. Each family contains a good point: for a group by
`exists_isGoodPoint`, for a single tag because the gradient of its phase is orthogonal to its
position and does not vanish.
-/

open Filter Topology
open scoped ContDiff Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {m k : ℕ} {D d e : ℝ} {X : Config k}

/-! ### A group of tags -/

/-- A sum over all pairs is a sum over the pairs in one order. -/
theorem sum_sum_eq_sum_lt {A : Fin k → Fin k → ℝ} (hA : ∀ i, A i i = 0) :
    ∑ i, ∑ j, A i j = ∑ i, ∑ j, if i < j then A i j + A j i else 0 := by
  have h1 : ∀ i j, A i j = (if i < j then A i j else 0) + if j < i then A i j else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h, hA]
    · simp [h, h.not_gt]
  have h2 : ∀ i j, (if i < j then A i j + A j i else 0) =
      (if i < j then A i j else 0) + if i < j then A j i else 0 := fun i j => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp only [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then A i j else 0)]

/-- The derivative of the Coulomb energy of the tags. -/
theorem exists_hasFDerivAt_tagEnergy (β : ℝ) (hX : IsSeparated X) :
    ∃ L : Config k →L[ℝ] ℝ, HasFDerivAt (fun X : Config k => -β * ∑ i, 1 / ‖pos X i‖ +
      ∑ i, ∑ j, if i < j then 1 / dist (pos X i) (pos X j) else 0) L X ∧
      ∀ v, L v = ∑ i, inner ℝ (tagForce β X i) (pos v i) := by
  have h1 : ∀ i, HasFDerivAt (fun X : Config k => 1 / ‖pos X i‖)
      (-(innerSL ℝ (unitForce (pos X i))).comp (posL i)) X := fun i => by
    have h := hasFDerivAt_norm_inv (ℓ := posL i) (c := 0) (x := X) (by simpa using hX.1 i)
    simp only [sub_zero] at h
    simp only [one_div]
    refine h.congr_fderiv ?_
    ext v
    simp [unitForce]
  have h2 : ∀ i j, HasFDerivAt (fun X : Config k =>
      if i < j then 1 / dist (pos X i) (pos X j) else 0)
      (if i < j then -(innerSL ℝ (unitForce (pos X i - pos X j))).comp (posL i - posL j) else 0)
      X := fun i j => by
    split_ifs with hij
    · have h := hasFDerivAt_norm_inv (ℓ := posL i - posL j) (c := 0) (x := X)
        (by simpa [sub_eq_zero] using hX.2 hij.ne)
      simp only [sub_zero] at h
      simp only [one_div, dist_eq_norm]
      refine h.congr_fderiv ?_
      ext v
      simp only [unitForce, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left, neg_mul,
        smul_eq_mul]
      rfl
    · exact hasFDerivAt_const _ _
  refine ⟨_, ((HasFDerivAt.fun_sum fun i _ => h1 i).const_mul (-β)).add
    (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => h2 i j), fun v => ?_⟩
  have h3 := sum_sum_eq_sum_lt (A := fun i j => inner ℝ (unitForce (pos X i - pos X j)) (pos v i))
    fun i => by simp
  have h4 : ∀ i j, inner ℝ (unitForce (pos X i - pos X j)) (pos v i) +
      inner ℝ (unitForce (pos X j - pos X i)) (pos v j) =
        inner ℝ (unitForce (pos X i - pos X j)) (pos v i - pos v j) := fun i j => by
    rw [← neg_sub (pos X i), unitForce_neg, inner_neg_left, inner_sub_right, ← sub_eq_add_neg]
  simp only [h4] at h3
  have h5 : ∀ i j, (if i < j then -(innerSL ℝ (unitForce (pos X i - pos X j))).comp
      (posL i - posL j) else 0 : Config k →L[ℝ] ℝ) v =
        -if i < j then inner ℝ (unitForce (pos X i - pos X j)) (pos v i - pos v j) else 0 :=
    fun i j => by split_ifs <;> simp [inner_sub_right]
  simp only [tagForce, inner_sub_left, sum_inner, Finset.sum_sub_distrib, h3, real_inner_smul_left,
    ← Finset.mul_sum, add_apply, sum_apply, h5,
    Finset.sum_neg_distrib, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, posL_apply, smul_eq_mul]
  ring

/-- **The gradient of the exponent.** -/
theorem exists_pos_gradient_tagExponent (mol : Molecule) (D : ℝ) (hX : IsSeparated X)
    (hX0 : X ≠ 0) : ∃ μ : ℝ, ∀ i, pos (∇ (tagExponent mol 1 D) X) i =
      (‖X‖ / D) • tagForce (mol.totalCharge - 1) X i + μ • pos X i := by
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_tagEnergy (mol.totalCharge - 1) hX
  have h1 : HasFDerivAt (fun X : Config k => ‖X‖) (‖X‖⁻¹ • innerSL ℝ X) X := by
    have h2 := (hasStrictFDerivAt_norm_sq X).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hX0))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp
    field_simp
  let V := -(mol.totalCharge - 1) * ∑ i, 1 / ‖pos X i‖ +
    ∑ i, ∑ j, if i < j then 1 / dist (pos X i) (pos X j) else 0
  have h3 : HasFDerivAt (tagExponent mol 1 D)
      ((‖X‖ / D) • L + V • D⁻¹ • ‖X‖⁻¹ • innerSL ℝ X) X := by
    refine (((h1.mul_const D⁻¹).mul hL).const_add ((3 * (k : ℝ) - 1) / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun Y => ?_)
    rw [tagExponent, Nat.cast_one, div_eq_mul_inv ‖Y‖]
    rfl
  refine ⟨V * D⁻¹ * ‖X‖⁻¹, fun i => ?_⟩
  let G : Config k := WithLp.toLp 2 fun q => ((‖X‖ / D) • tagForce (mol.totalCharge - 1) X q.1 +
    (V * D⁻¹ * ‖X‖⁻¹) • pos X q.1) q.2
  have h5 : ∇ (tagExponent mol 1 D) X = G := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, h3.fderiv, inner_eq_sum_pos]
    have h6 : ∀ i, pos G i = (‖X‖ / D) • tagForce (mol.totalCharge - 1) X i +
      (V * D⁻¹ * ‖X‖⁻¹) • pos X i := fun i => rfl
    simp only [h6, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← inner_eq_sum_pos, ← hLv, add_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  rw [h5]
  rfl

theorem tagExponent_turn (mol : Molecule) (D : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) (X : Config k) :
    tagExponent mol 1 D (turn O X) = tagExponent mol 1 D X := by
  simp only [tagExponent, LinearIsometryEquiv.norm_map, pos_turn, LinearIsometryEquiv.dist_map]

/-- The formal solution of a group is a family without electrons that left before. -/
theorem IsFormalSolution.isSolutionFamily {𝒞 : Set (Config k)} {b : ℕ → ℝ → ℝ → Config k → R3 → ℂ}
    (h : IsFormalSolution mol D e 𝒞 (tagExponent mol 1 D) b) (h𝒞 : IsDirectionCone 𝒞)
    (hk : 1 ≤ k) :
    IsSolutionFamily mol D e {p : Config 0 × Config k | p.2 ∈ 𝒞} fun _ => tagExponent mol 1 D where
  isOpen := h𝒞.isOpen.preimage continuous_snd
  cone _ _ := h𝒞
  smooth _ _ := (isConeExponent_tagExponent mol 1 D h𝒞 hk).smooth
  degree p hp t ht := by
    simpa [Real.exp_log ht] using
      (isConeExponent_tagExponent mol 1 D h𝒞 hk).degree (Real.log t) p.2 hp
  turn_eq O _ X := tagExponent_turn mol D O X
  solution _ _ := ⟨b, h⟩

/-- A group of two or more tags has a good direction. -/
theorem exists_isGoodPoint_tagExponent (mol : Molecule) (hD : 0 < D) {𝒞 : Set (Config k)}
    (h𝒞 : IsDirectionCone 𝒞) (hk : 2 ≤ k) :
    ∃ X ∈ 𝒞, ‖X‖ = D ∧ ∃ i₀, IsGoodPoint (pos X) (pos (∇ (tagExponent mol 1 D) X)) i₀ := by
  obtain ⟨X, hX, i₀, h⟩ :=
    exists_isGoodPoint h𝒞.isOpen h𝒞.nonempty h𝒞.separated hk (mol.totalCharge - 1)
  have hX0 : X ≠ 0 := (h𝒞.isOpenCone (by omega)).ne_zero X hX
  have ht : 0 < D / ‖X‖ := div_pos hD (norm_pos_iff.2 hX0)
  have hX' := h𝒞.smul_mem _ ht X hX
  have hn : ‖(D / ‖X‖) • X‖ = D := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hX0)]
  obtain ⟨μ, hμ⟩ := exists_pos_gradient_tagExponent mol D (h𝒞.separated _ hX')
    ((h𝒞.isOpenCone (by omega)).ne_zero _ hX')
  refine ⟨_, hX', hn, i₀, ?_⟩
  have h1 := h.smul_add (μ := μ * (D / ‖X‖)) ht.ne' (inv_ne_zero (pow_ne_zero 2 ht.ne'))
  convert h1 using 1 <;> funext i
  · exact pos_smul _ _ _
  · rw [hμ, hn, div_self hD.ne', one_smul, tagForce_smul _ ht, pos_smul, smul_smul]

/-! ### A single tag -/

theorem outerPhase_turn (D d : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) (Y : Config m) (x : Config 1) :
    outerPhase D d (turn O Y) (turn O x) = outerPhase D d Y x := by
  simp only [outerPhase, LinearIsometryEquiv.norm_map, pos_turn, ← map_smul, ← map_sub]

theorem outerPhase_smul (D d : ℝ) (Y : Config m) {t : ℝ} (ht : 0 < t) (x : Config 1) :
    outerPhase D d Y (t • x) = outerPhase D d Y x := by
  have h1 : (d / ‖t • x‖) • pos (t • x) 0 = (d / ‖x‖) • pos x 0 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, pos_smul, smul_smul]
    congr 1
    field_simp
  simp only [outerPhase, h1]

theorem config_one_ne_zero {x : Config 1} (hx : IsSeparated x) : x ≠ 0 := fun h =>
  hx.1 0 (by simp [h, pos_zero])

theorem contDiffAt_outerPhase {n : WithTop ℕ∞} {Y : Config m} {x : Config 1} (hx : x ≠ 0)
    (h : ∀ i, (D / ‖Y‖) • pos Y i ≠ (d / ‖x‖) • pos x 0) :
    ContDiffAt ℝ n (outerPhase D d Y) x := by
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ n (fun x : Config 1 => (d / ‖x‖) • pos x 0) x :=
    (contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.2 hx)).smul
      (posL 0).contDiff.contDiffAt
  have h2 := sub_ne_zero.2 (h i)
  exact contDiffAt_const.div ((contDiffAt_const.sub h1).norm ℝ h2) (norm_ne_zero_iff.2 h2)

/-- The gradient of the phase of a single tag is orthogonal to its position. -/
theorem inner_gradient_outerPhase {Y : Config m} {x : Config 1}
    (hd : DifferentiableAt ℝ (outerPhase D d Y) x) :
    inner ℝ (pos x 0) (pos (∇ (outerPhase D d Y) x) 0) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => outerPhase D d Y (t • x))
      (fderiv ℝ (outerPhase D d Y) x x) 1 := by
    have h2 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by simpa using hd.hasFDerivAt) h2
  have h3 : HasDerivAt (fun t : ℝ => outerPhase D d Y (t • x)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (outerPhase D d Y x)).congr_of_eventuallyEq
      ((lt_mem_nhds one_pos).mono fun t ht => outerPhase_smul D d Y ht x)
  have h4 := inner_eq_sum_pos (∇ (outerPhase D d Y) x) x
  rw [inner_gradient_left, h1.unique h3, Fin.sum_univ_one] at h4
  rw [real_inner_comm, ← h4]

/-- The formal solutions of a single tag form a family. -/
theorem isSolutionFamily_outerPhase {𝒲 : Set (Config m × Config 1)} (h𝒲 : IsOpen 𝒲)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ p ∈ 𝒲, (s • p.1, t • p.2) ∈ 𝒲)
    (h : ∀ p ∈ 𝒲, IsSeparated p.2 ∧ ∀ i, (D / ‖p.1‖) • pos p.1 i ≠ (d / ‖p.2‖) • pos p.2 0)
    (hb : ∀ p ∈ 𝒲, ∃ b, IsFormalSolution mol d e {x | (p.1, x) ∈ 𝒲} (outerPhase D d p.1) b) :
    IsSolutionFamily mol d e 𝒲 (outerPhase D d) where
  isOpen := h𝒲
  cone p hp :=
    { isOpen := h𝒲.preimage (Continuous.prodMk_right p.1)
      nonempty := ⟨p.2, hp⟩
      smul_mem := fun t ht x hx => by simpa using hs 1 t one_pos ht _ hx
      separated := fun x hx => (h _ hx).1 }
  smooth _ _ x hx := (contDiffAt_outerPhase (config_one_ne_zero (h _ hx).1)
    (h _ hx).2).contDiffWithinAt
  degree p _ _ ht := outerPhase_smul D d p.1 ht p.2
  turn_eq := outerPhase_turn D d
  solution := hb

theorem isGoodPoint_single {v g : Fin 1 → R3} (hv : v 0 ≠ 0) (hg : g 0 ≠ 0)
    (h : inner ℝ (v 0) (g 0) = 0) : IsGoodPoint v g 0 where
  independent := LinearIndependent.pair_iff.2 fun s t hst => by
    have h1 := congrArg (inner ℝ (v 0)) hst
    have h2 := congrArg (inner ℝ (g 0)) hst
    rw [inner_add_right, inner_smul_right, inner_smul_right, h, inner_zero_right, mul_zero,
      add_zero] at h1
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, h, inner_zero_right,
      mul_zero, zero_add] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_right (inner_self_ne_zero.2 hv),
      (mul_eq_zero.1 h2).resolve_right (inner_self_ne_zero.2 hg)⟩
  other _ _ i hi := (hi (Subsingleton.elim i 0)).elim
  pair _ _ i j hij := (hij.ne (Subsingleton.elim i j)).elim

end MolecularGround
