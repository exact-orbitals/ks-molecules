module

public import MolecularGround.Analysis.ConeBarrier
public import MolecularGround.Analysis.ConeSymbols

/-!
# The Coulomb energy and homogeneous functions as symbols

Near a direction `ν` in which the electrons that leave are separated from each other and from the
others, their Coulomb energy is a symbol of degree `-1` and of every order (`isSymbol_tagEnergy`).
A smooth homogeneous function of their positions is a symbol of its degree
(`isSymbol_of_hasDegree`): its derivatives along rotations are homogeneous of the same degree.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- For directions near `ν` the electrons at `X` are at a distance of order `|X|` from zero and from
each other. -/
def IsSeparatedNear (ν : Config m) (κ c : ℝ) : Prop :=
  ∀ X : Config m, (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → (∀ j, c * ‖X‖ ≤ ‖pos X j‖) ∧
    ∀ j k, j ≠ k → c * ‖X‖ ≤ ‖pos X j - pos X k‖

namespace Division

variable {e : Division n m q} {a b : Fin m × Fin 3} {h : a ≠ b} {ν : Config m} {k : ℕ} {κ c p : ℝ}

/-- **The Coulomb energy of the electrons that leave.** -/
theorem isSymbol_tagEnergy (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hc : 0 < c) (hsep : IsSeparatedNear ν κ c)
    (mol : Molecule) :
    e.IsSymbol h ν (-1) k fun _ x => mol.tagEnergy (e.leaving x) (e.staying x) := by
  have hpos : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 2 → t ≤ κ → ∀ x ∈ e.patch ν t,
      (∀ j, c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j‖) ∧
        ∀ j k, j ≠ k → c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j - pos (e.leaving x) k‖ :=
    fun ht ht' htκ x hx => hsep _ ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (e.patch_geometry hν ht ht' hx).2.2.1)
  -- The three kinds of distances.
  have h1 : ∀ (i : Fin m) (j : Fin q), e.IsSymbol h ν (-1) k fun _ x =>
      1 / ‖pos (e.leaving x) i - pos (e.staying x) j‖ := fun i j => by
    set t := min (min (1 / 2) κ) (c ^ 2 / 32) with ht
    have ht0 : 0 < t := by positivity
    have h2 := isSymbol_inv_dist (e := e) (h := h) (k := k) hν
      ((posL i).comp e.leavingL - (posL j).comp e.stayingL) 0 (half_pos hc) ht0 fun x hx => by
        have h3 := (hpos ht0 ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) x hx).1 i
        have h4 := (e.patch_geometry hν ht0 ((min_le_left _ _).trans (min_le_left _ _)) hx).2.2.2
        have h5 : ‖e.staying x‖ ≤ c / 2 * ‖e.leaving x‖ := by
          refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have := min_le_right (min (1 / 2) κ) (c ^ 2 / 32)
          linarith
        have h6 := norm_pos_le (e.staying x) j
        have h7 := norm_sub_norm_le (pos (e.leaving x) i) (pos (e.staying x) j)
        rw [sub_zero]
        change _ ≤ ‖pos (e.leaving x) i - pos (e.staying x) j‖
        linarith
    convert h2 using 3 with s x
    rw [one_div, sub_zero]
    rfl
  have h2 : ∀ (i : Fin m) (P : R3), e.IsSymbol h ν (-1) k fun _ x =>
      1 / ‖pos (e.leaving x) i - P‖ := fun i P => by
    set t := min (min (1 / 2) κ) (c / (4 * ‖P‖ + 1)) with ht
    have ht0 : 0 < t := by positivity
    have h2 := isSymbol_inv_dist (e := e) (h := h) (k := k) hν ((posL i).comp e.leavingL) P
      (half_pos hc) ht0 fun x hx => by
        have h3 := (hpos ht0 ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) x hx).1 i
        have h4 := (e.patch_geometry hν ht0 ((min_le_left _ _).trans (min_le_left _ _)) hx).2.1
        have h5 : (4 * ‖P‖ + 1) / c ≤ ‖x‖ := by
          refine le_trans ?_ hx.1
          rw [← inv_div]
          exact inv_anti₀ ht0 (min_le_right _ _)
        rw [div_le_iff₀ hc] at h5
        have h7 := norm_sub_norm_le (pos (e.leaving x) i) P
        change _ ≤ ‖pos (e.leaving x) i - P‖
        nlinarith
    convert h2 using 3 with s x
    rw [one_div]
    rfl
  have h3 : ∀ i j : Fin m, e.IsSymbol h ν (-1) k fun _ x =>
      if i < j then 1 / dist (pos (e.leaving x) i) (pos (e.leaving x) j) else 0 := fun i j => by
    by_cases hij : i < j
    · simp only [hij, ite_true]
      have h2 := isSymbol_inv_dist (e := e) (h := h) (k := k) (t := min (1 / 2) κ) hν
        ((posL i).comp e.leavingL - (posL j).comp e.leavingL) 0 hc (by positivity) fun x hx => by
          rw [sub_zero]
          exact (hpos (by positivity) (min_le_left _ _) (min_le_right _ _) x hx).2 i j hij.ne
      convert h2 using 3 with s x
      rw [one_div, dist_eq_norm, sub_zero]
      rfl
    · simp only [hij, ite_false]
      exact isSymbol_zero
  have h4 := (isSymbol_sum (s := Finset.univ) fun i _ =>
    (isSymbol_sum (s := Finset.univ) fun j _ => h1 i j).add
      (isSymbol_sum (s := Finset.univ) fun a _ =>
        (h2 i (mol.position a)).const_mul hν (-(mol.charge a)))).add
    (isSymbol_sum (s := Finset.univ) fun i _ => isSymbol_sum (s := Finset.univ) fun j _ => h3 i j)
  convert h4 using 3 with s x
  simp only [Molecule.tagEnergy, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The difference quotients of the Coulomb energy. The part without the electrons that leave does
not change. -/
lemma isSymbol_turnDiff_coulombEnergy (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hc : 0 < c)
    (hsep : IsSeparatedNear ν κ c) (mol : Molecule) :
    e.IsSymbol h ν (-1) k (e.turnDiff h fun _ => mol.coulombEnergy) := by
  have h1 := (isSymbol_tagEnergy (e := e) (h := h) (k := k + 1) hν hκ hc hsep mol).2
  convert h1 using 1
  funext s x
  have h2 : ∀ y, mol.coulombEnergy y =
      mol.coulombEnergy (e.staying y) + mol.tagEnergy (e.leaving y) (e.staying y) := fun y => by
    rw [← coulombEnergy_join, e.join_leaving_staying]
  simp only [turnDiff]
  rw [h2, h2 x, staying_turn, add_sub_add_left_eq_sub]

/-! ## Homogeneous functions -/

lemma isSymbol_of_iterate {σ : ℝ → Config n → ℝ}
    (h1 : ∀ j ≤ k, e.IsBoundedSymbol ν p ((e.turnDiff h)^[j] σ)) : e.IsSymbol h ν p k σ := by
  induction k generalizing σ with
  | zero => exact h1 0 le_rfl
  | succ k ih => exact ⟨h1 0 (Nat.zero_le _), ih fun j hj => h1 (j + 1) (Nat.succ_le_succ hj)⟩

/-- Repeated differences of a function with bounded derivatives. -/
lemma abs_fwdDiff_iterate_le {G : ℕ → ℝ → ℝ} (hG : ∀ j θ, HasDerivAt (G j) (G (j + 1) θ) θ)
    {k : ℕ} {M : ℝ} (hM : ∀ θ, |G k θ| ≤ M) (s θ : ℝ) :
    |(fwdDiff s)^[k] (G 0) θ| ≤ |s| ^ k * M := by
  induction k generalizing G M with
  | zero => simpa using hM θ
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (G := fun j => fwdDiff s (G j)) (M := |s| * M) (fun j θ => ?_) fun θ => ?_
    · exact h1.trans (le_of_eq (by ring))
    · exact ((hG j (θ + s)).comp_add_const θ s).sub (hG j θ)
    · have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
        (fun x _ => (hG k x).hasDerivWithinAt) (fun x _ => hM x) (Set.mem_univ θ)
        (Set.mem_univ (θ + s))
      simpa [fwdDiff, mul_comm] using h2

/-- The derivative along the rotations. -/
def alongRotation (a b : Fin m × Fin 3) (G : Config m → ℝ) (X : Config m) : ℝ :=
  fderiv ℝ G X (rotationGenerator a b X)

lemma hasDerivAt_comp_rotation {G : Config m → ℝ} (hG : ContDiffOn ℝ ∞ G {0}ᶜ) (h : a ≠ b)
    {X : Config m} (hX : X ≠ 0) (θ : ℝ) : HasDerivAt (fun θ => G (rotation h θ X))
      (alongRotation a b G (rotation h θ X)) θ := by
  have h1 : rotation h θ X ∈ ({0}ᶜ : Set (Config m)) := by
    simpa using hX
  exact ((hG.contDiffAt (isOpen_compl_singleton.mem_nhds h1)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rotation h X θ)

lemma contDiffOn_alongRotation {G : Config m → ℝ} (hG : ContDiffOn ℝ ∞ G {0}ᶜ) :
    ContDiffOn ℝ ∞ (alongRotation a b G) {0}ᶜ :=
  (hG.fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
    (rotationGenerator a b).contDiff.contDiffOn

lemma hasDegree_alongRotation {G : Config m → ℝ} (hG : ContDiffOn ℝ ∞ G {0}ᶜ)
    (hp : HasDegree {0}ᶜ G p) (h : a ≠ b) : HasDegree {0}ᶜ (alongRotation a b G) p := by
  intro l X hX
  have hX' : Real.exp l • X ≠ 0 := smul_ne_zero (Real.exp_pos l).ne' hX
  have h1 := hasDerivAt_comp_rotation hG h hX' 0
  have h2 := (hasDerivAt_comp_rotation hG h hX 0).const_mul (Real.exp (p * l))
  have h3 : (fun θ => G (rotation h θ (Real.exp l • X))) =
      fun θ => Real.exp (p * l) * G (rotation h θ X) := by
    funext θ
    rw [map_smul, hp l _ (by simpa using hX), smul_eq_mul]
  rw [h3] at h1
  simpa only [rotation_zero, smul_eq_mul] using h1.unique h2

/-- A smooth homogeneous function of the electrons that leave, on all positions but zero. -/
lemma isSymbol_of_hasDegree_compl {G : Config m → ℝ} (hν : ‖ν‖ = 1)
    (hG : ContDiffOn ℝ ∞ G {0}ᶜ) (hp : HasDegree {0}ᶜ G p) :
    e.IsSymbol h ν p k fun _ x => G (e.leaving x) := by
  have h1 : ∀ j, ContDiffOn ℝ ∞ ((alongRotation a b)^[j] G) {0}ᶜ ∧
      HasDegree {0}ᶜ ((alongRotation a b)^[j] G) p := fun j => by
    induction j with
    | zero => exact ⟨hG, hp⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨contDiffOn_alongRotation ih.1, hasDegree_alongRotation ih.1 ih.2 h⟩
  have hm : Measurable fun x : Config n => G (e.leaving x) :=
    (measurable_of_continuousOn_compl_singleton 0 hG.continuousOn).comp
      e.continuous_leaving.measurable
  have hm' : ∀ j s, Measurable ((e.turnDiff h)^[j] (fun _ x => G (e.leaving x)) s) := fun j => by
    induction j with
    | zero => exact fun _ => hm
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact measurable_turnDiff ih
  refine isSymbol_of_iterate fun j _ => ?_
  obtain ⟨C, hC, h2⟩ := (h1 j).2.exists_abs_le (h1 j).1.continuousOn
  refine ⟨hm' j, 1 / 2, by positivity, C, fun s hs x hx => ?_⟩
  have hr := (e.patch_geometry hν (by positivity) le_rfl hx).1
  have hX : e.leaving x ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 := e.turnDiff_iterate h (fun x => G (e.leaving x)) j s 0 x
  rw [turn_zero] at h3
  simp only [leaving_turn] at h3
  have h4 := abs_fwdDiff_iterate_le (G := fun j θ => (alongRotation a b)^[j] G
      (rotation h θ (e.leaving x))) (fun j θ => by
        rw [Function.iterate_succ_apply']
        exact hasDerivAt_comp_rotation (h1 j).1 h hX θ) (k := j)
      (fun θ => (h2 _ (by simpa using hX)).trans_eq (by rw [LinearIsometryEquiv.norm_map])) s 0
  rw [h3, smul_eq_mul, abs_mul, abs_pow, abs_inv]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (abs_pos.2 hs.1.ne').ne', one_pow, one_mul]

/-- **A smooth homogeneous function of the electrons that leave.** -/
theorem isSymbol_of_hasDegree {𝒞 : Set (Config m)} (h𝒞 : IsOpen 𝒞) {f : Config m → ℝ}
    (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hcone : ∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞)
    (hf : ContDiffOn ℝ ∞ f 𝒞) (hp : HasDegree 𝒞 f p) {σ : ℝ → Config n → ℝ}
    (hσ : ∀ s, Measurable (σ s)) (h1 : ∀ s x, e.leaving x ∈ 𝒞 → σ s x = f (e.leaving x)) :
    e.IsSymbol h ν p k σ := by
  -- A smooth function on all positions but zero that agrees with `f` near `ν`.
  set χ : Config m → ℝ := fun X => 1 - ‖X‖⁻¹ * coneBarrier κ ν X with hχ
  have hχs : ContDiffOn ℝ ∞ χ {0}ᶜ := contDiffOn_const.sub (ContDiffOn.mul
    (fun X hX => ((contDiffAt_norm ℝ hX).inv (norm_ne_zero_iff.2 hX)).contDiffWithinAt)
    (contDiffOn_coneBarrier κ ν))
  have hχd : ∀ (l : ℝ) (X : Config m), χ (Real.exp l • X) = χ X := fun l X => by
    simp only [hχ]
    rw [coneBarrier_smul κ ν (Real.exp_pos l), norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le,
      mul_inv]
    field_simp
  set G : Config m → ℝ := fun X => χ X * f X with hG
  have hGs : ContDiffOn ℝ ∞ G {0}ᶜ := by
    intro X hX
    by_cases hc : (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ
    · exact (((hχs X hX).contDiffAt (isOpen_compl_singleton.mem_nhds hX)).mul
        (hf.contDiffAt (h𝒞.mem_nhds (hcone X hX hc)))).contDiffWithinAt
    · have h2 : ∀ᶠ Y in 𝓝 X, ⟪ν, Y⟫_ℝ < (1 - κ) * ‖Y‖ ∧ Y ≠ 0 :=
        (((continuous_const.inner continuous_id).tendsto X).eventually_lt
          ((continuous_const.mul continuous_norm).tendsto X) (not_le.1 hc)).and
          (isOpen_compl_singleton.mem_nhds hX)
      refine ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [h2] with Y hY
      have h3 : coneBarrier κ ν Y = ‖Y‖ := coneBarrier_eq_norm hκ
        (hY.1.le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      simp only [hG, hχ]
      rw [h3, inv_mul_cancel₀ (norm_ne_zero_iff.2 hY.2), sub_self, zero_mul]
  have hGd : HasDegree {0}ᶜ G p := by
    intro l X hX
    simp only [hG, hχd, smul_eq_mul]
    by_cases hc : (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ
    · rw [hp l X (hcone X hX hc), smul_eq_mul]
      ring
    · have h3 : coneBarrier κ ν X = ‖X‖ := coneBarrier_eq_norm hκ
        ((not_le.1 hc).le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      simp only [hχ]
      rw [h3, inv_mul_cancel₀ (norm_ne_zero_iff.2 hX), sub_self, zero_mul, zero_mul, mul_zero]
  refine (isSymbol_of_hasDegree_compl (e := e) (h := h) (k := k) hν hGs hGd).congr hν
    ⟨min (1 / 2) (κ / 8), by positivity, fun s _ x hx => ?_⟩ hσ
  have h2 := e.patch_geometry hν (by positivity) (min_le_left _ _) hx
  have h3 : (1 - κ / 8) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (by linarith [min_le_right (1 / 2) (κ / 8)])
      (norm_nonneg _)).trans h2.2.2.1
  have hX : e.leaving x ≠ 0 := norm_pos_iff.1 (by linarith [h2.1])
  rw [h1 s x (hcone _ hX ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h3))]
  simp only [hG, hχ]
  rw [coneBarrier_eq_zero hκ h3, mul_zero, sub_zero, one_mul]

end Division

end MolecularGround
