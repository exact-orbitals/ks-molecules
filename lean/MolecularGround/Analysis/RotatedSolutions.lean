module

public import MolecularGround.Analysis.PointExpansion
public import MolecularGround.Analysis.RootPoint
public import MolecularGround.Analysis.RootSolution
public import MolecularGround.Analysis.Rotations

/-!
# One series for all rotations of a formal solution

A formal solution at a point `X₀` and the formal solution at the rotated point `O X₀` have Taylor
series with the same directions, the same phase and the same inverse distances. Only the coordinates
of the tags are rotated (`IsSolutionFamily.exists_pointSolution`).
-/

open Filter Topology MvPowerSeries TopologicalSpace
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-- Formal solutions of `k` tags of rate `D` at the level `e` for an open set `𝒲` of pairs `(Y, X)`,
where `Y` stands for electrons that left before. The phase `κ Y` does not change when the whole
picture is rotated. -/
structure IsSolutionFamily (mol : Molecule) {m k : ℕ} (D e : ℝ) (𝒲 : Set (Config m × Config k))
    (κ : Config m → Config k → ℝ) : Prop where
  isOpen : IsOpen 𝒲
  cone : ∀ p ∈ 𝒲, IsDirectionCone {X | (p.1, X) ∈ 𝒲}
  smooth : ∀ p ∈ 𝒲, ContDiffOn ℝ ∞ (κ p.1) {X | (p.1, X) ∈ 𝒲}
  degree : ∀ p ∈ 𝒲, ∀ t : ℝ, 0 < t → κ p.1 (t • p.2) = κ p.1 p.2
  turn_eq : ∀ (O : R3 ≃ₗᵢ[ℝ] R3) Y X, κ (turn O Y) (turn O X) = κ Y X
  solution : ∀ p ∈ 𝒲, ∃ b, IsFormalSolution mol D e {X | (p.1, X) ∈ 𝒲} (κ p.1) b

variable {mol : Molecule} {m k d : ℕ} {D e : ℝ} {𝒲 : Set (Config m × Config k)}
  {κ : Config m → Config k → ℝ} {p : Config m × Config k}

/-- The directions `X` with `(Y, X) ∈ 𝒲`. -/
def IsSolutionFamily.slice (h : IsSolutionFamily mol D e 𝒲 κ) (hp : p ∈ 𝒲) : Opens (Config k) :=
  ⟨{X | (p.1, X) ∈ 𝒲}, (h.cone p hp).isOpen⟩

/-- The coordinates of the tags in the basis `w`. -/
def tagCoord (w : OrthonormalBasis (Fin d) ℝ (Config k)) : Fin k → Fin 3 → Fin d → ℂ :=
  fun i j a => w a (i, j)

/-- The inverse distances of the tags. -/
def tagInverse (U : Opens (Config k)) (w : OrthonormalBasis (Fin d) ℝ (Config k)) (X₀ : Config k)
    (p : Fin k × Fin k) : MvPowerSeries (Fin d) ℂ :=
  taylorAt w X₀ (smoothOf U fun X =>
    if p.1 = p.2 then 1 / ‖pos X p.1‖ else 1 / dist (pos X p.1) (pos X p.2))

theorem taylorAt_linear {U : Opens (Config k)} {X₀ : Config k} (hX₀ : X₀ ∈ U)
    (w : OrthonormalBasis (Fin d) ℝ (Config k)) (l : Config k →L[ℝ] ℝ) :
    taylorAt w X₀ (smoothOf U l) = ∑ a, C (l (w a) : ℂ) * coordSeries U X₀ w a := by
  have h : ∀ a, (C (l (w a) : ℂ) : MvPowerSeries (Fin d) ℂ) =
      taylorAt w X₀ (algebraMap ℂ (smoothRing U) (l (w a))) := fun a => (AlgHom.commutes _ _).symm
  simp only [h, coordSeries, ← map_mul, ← map_sum]
  refine taylorAt_congr hX₀ fun X _ => ?_
  have h1 : l X = ∑ a, l (w a) * inner ℝ (w a) X := by
    conv_lhs => rw [← w.sum_repr X, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, smul_eq_mul, mul_comm, w.repr_apply_apply]
  rw [smoothOf_apply l.contDiff.contDiffOn, h1, Complex.ofReal_sum]
  refine Eq.symm ((map_sum (valueAt X) _ _).trans (Finset.sum_congr rfl fun a _ => ?_))
  refine (map_mul (valueAt X) _ _).trans ?_
  rw [Complex.ofReal_mul]
  exact congrArg _ (smoothOf_apply (contDiff_const.inner ℝ contDiff_id).contDiffOn X)

/-- The rays through a point. -/
theorem IsSolutionFamily.exists_rays (h : IsSolutionFamily mol D e 𝒲 κ) (hp : p ∈ 𝒲) (hk : 1 ≤ k)
    (hD : 0 < D) (hp2 : ‖p.2‖ = D) (w : OrthonormalBasis (Fin d) ℝ (Config k)) :
    ∃ R : Rays (Fin d), R.rate = D ∧ R.V = coordSeries (h.slice hp) p.2 w ∧
      R.κ = taylorAt w p.2 (smoothOf (h.slice hp) (κ p.1)) ∧
      C R.rate * R.r⁻¹ = taylorAt w p.2 (smoothOf (h.slice hp) fun X => D / ‖X‖) := by
  let U := h.slice hp
  have hX₀ : p.2 ∈ U := hp
  have h0 : ∀ X ∈ U, X ≠ 0 := ((h.cone p hp).isOpenCone hk).ne_zero
  have hn : ContDiffOn ℝ ∞ (fun X : Config k => ‖X‖) U := contDiffOn_id.norm ℝ h0
  have hi : ContDiffOn ℝ ∞ (fun X : Config k => D / ‖X‖) U :=
    contDiffOn_const.div hn fun X hX => norm_ne_zero_iff.2 (h0 X hX)
  have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have hw : ∀ a, (smoothOf U fun X => inner ℝ (w a) X).1 = fun X => ((inner ℝ (w a) X : ℝ) : ℂ) :=
    fun a => funext fun X => smoothOf_apply (contDiff_const.inner ℝ contDiff_id).contDiffOn X
  let R : Rays (Fin d) :=
    { rate := D
      V := coordSeries U p.2 w
      r := taylorAt w p.2 (smoothOf U fun X => ‖X‖)
      κ := taylorAt w p.2 (smoothOf U (κ p.1))
      z₀ := 0
      rate_ne := hD0
      pderiv_V := fun l a => by
        rw [coordSeries, pderiv_taylorAt, taylorAt_congr hX₀
          (g := algebraMap ℂ _ (if l = a then 1 else 0)) fun X hX => ?_, AlgHom.commutes]
        · split_ifs <;> simp
        · rw [smoothDeriv_apply _ _ hX, hw]
          refine (congrArg (fun L : Config k →L[ℝ] ℂ => L (w l))
            (Complex.ofRealCLM.comp (innerSL ℝ (w a))).hasFDerivAt.fderiv).trans ?_
          change ((inner ℝ (w a) (w l) : ℝ) : ℂ) = if l = a then 1 else 0
          rw [w.inner_eq_ite, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
          exact if_congr eq_comm rfl rfl
      r_sq := by
        simp only [coordSeries, ← map_mul, ← map_sum]
        refine taylorAt_congr hX₀ fun X _ => ?_
        refine (map_sum (valueAt X) _ _).trans ?_
        change ∑ a, (smoothOf U fun X => inner ℝ (w a) X).1 X *
          (smoothOf U fun X => inner ℝ (w a) X).1 X = (smoothOf U fun X => ‖X‖).1 X *
            (smoothOf U fun X => ‖X‖).1 X
        rw [smoothOf_apply hn]
        simp only [hw]
        rw [← Complex.ofReal_mul, ← pow_two, ← w.sum_sq_norm_inner_right, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, pow_two,
          Complex.ofReal_mul]
      r_zero := by rw [constantCoeff_taylorAt, smoothOf_apply hn, hp2]
      radial_κ := by
        refine (sum_coordSeries_pderiv hX₀ (c := 0) fun X hX => ?_).trans (map_zero _)
        refine fderiv_self_of_exp _ hX fun l => ?_
        rw [smoothOf_apply (h.smooth p hp), smoothOf_apply (h.smooth p hp), mul_zero, add_zero]
        exact congrArg _ (h.degree (p.1, X) hX _ (Real.exp_pos l))
      radial_z₀ := by simp }
  refine ⟨R, rfl, rfl, rfl, ?_⟩
  have h1 : taylorAt w p.2 (smoothOf U fun X => D / ‖X‖) * R.r = C R.rate := by
    rw [← map_mul]
    refine (taylorAt_congr hX₀ (g := algebraMap ℂ _ (D : ℂ)) fun X hX => ?_).trans
      (AlgHom.commutes _ _)
    refine (map_mul (valueAt X) _ _).trans ?_
    change (smoothOf U fun X => D / ‖X‖).1 X * (smoothOf U fun X => ‖X‖).1 X = D
    rw [smoothOf_apply hi, smoothOf_apply hn, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (h0 X hX))]
  rw [← h1, mul_assoc, R.r_mul_inv, mul_one]

/-- The entries of the matrix of a rotation. -/
theorem matrix_apply {O : R3 ≃ₗᵢ[ℝ] R3} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ (x : R3) j, (O x j : ℂ) = ∑ l, M j l * x l) (i j : Fin 3) :
    M j i = (O (EuclideanSpace.single i 1) j : ℂ) := by
  rw [hM, Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem transpose_mul_self {O : R3 ≃ₗᵢ[ℝ] R3} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ (x : R3) j, (O x j : ℂ) = ∑ l, M j l * x l) : M.transpose * M = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : inner ℝ (O (EuclideanSpace.single i 1)) (O (EuclideanSpace.single i' 1)) =
      if i = i' then (1 : ℝ) else 0 := by
    rw [O.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  rw [PiLp.inner_apply] at h1
  have h2 := congrArg Complex.ofReal h1
  rw [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, matrix_apply hM, matrix_apply hM, ← Complex.ofReal_mul]
  simp [mul_comm]

theorem tagPoly_congr {A : Type*} [CommRing A] [Algebra ℂ A] {χ : Fin k → A}
    {χ' χ'' : Fin k → Fin k → A} {x : Fin k → Fin 3 → A} (h : ∀ i j, i < j → χ' i j = χ'' i j)
    (g : ℕ) : tagPoly mol χ χ' x g = tagPoly mol χ χ'' x g := by
  have h1 : ∀ i j, (if i < j then χ' i j else 0) = if i < j then χ'' i j else 0 := fun i j =>
    ite_congr rfl (h i j) fun _ => rfl
  simp only [tagPoly, h1]

section Rotated

variable (h : IsSolutionFamily mol D e 𝒲 κ) (hp : p ∈ 𝒲) {R : Rays (Fin d)}
  {w : OrthonormalBasis (Fin d) ℝ (Config k)} (hV : R.V = coordSeries (h.slice hp) p.2 w)
include hV

/-- **The formal solutions at all rotated points have the same series.** -/
theorem IsSolutionFamily.exists_pointSolution (hk : 1 ≤ k)
    (hκ : R.κ = taylorAt w p.2 (smoothOf (h.slice hp) (κ p.1)))
    (hν : C R.rate * R.r⁻¹ = taylorAt w p.2 (smoothOf (h.slice hp) fun X => D / ‖X‖))
    {P S : expDecaying →ₗ[ℂ] expDecaying} (hP : IsReducedPair mol e P S) {O : R3 ≃ₗᵢ[ℝ] R3}
    (hO : (turn O p.1, turn O p.2) ∈ 𝒲) {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ (x : R3) j, (O x j : ℂ) = ∑ l, M j l * x l) :
    ∃ (A₀ : R3 → ℂ) (a : ℂ) (A : expDecaying) (γ : ℂ) (g : _), IsBoundState mol e A₀ ∧ A₀ 0 = 0 ∧
      a ≠ 0 ∧ A.1 = a • A₀ ∧ IsPointSolution P S
        (tagPoly mol (fun i => tagInverse (h.slice hp) w p.2 (i, i))
          (fun i j => tagInverse (h.slice hp) w p.2 (i, j))
          fun i j => R.coord (Rays.matCoord M (tagCoord w i) j))
        (C R.rate * R.r⁻¹) R.V R.κ γ A g := by
  let U := h.slice hp
  let U' := h.slice hO
  let T : Config k ≃ₗᵢ[ℝ] Config k := turn O
  have hX₀ : p.2 ∈ U := hp
  have hX₀' : T p.2 ∈ U' := hO
  have hU : ∀ X ∈ U, IsSeparated X := (h.cone p hp).separated
  have hU' : ∀ X ∈ U', IsSeparated X := (h.cone _ hO).separated
  have h0 : ∀ X ∈ U, X ≠ 0 := ((h.cone p hp).isOpenCone hk).ne_zero
  have h0' : ∀ X ∈ U', X ≠ 0 := ((h.cone _ hO).isOpenCone hk).ne_zero
  obtain ⟨b, hb⟩ := h.solution _ hO
  obtain ⟨g, A, hA, a, ha, haA⟩ := IsFormalSolution.exists_pointSolution (U := U') hb
    (h.cone _ hO) hk (h.smooth _ hO) hP (w.map T) hX₀'
  -- a function that is moved with the picture
  have key : ∀ {f f' : Config k → ℝ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ f' U' →
      (∀ X, f' (T X) = f X) → taylorAt (w.map T) (T p.2) (smoothOf U' f') =
        taylorAt w p.2 (smoothOf U f) := fun {f f'} hf hf' hff => by
    refine taylorAt_map (T.toContinuousLinearEquiv : Config k →L[ℝ] Config k) hX₀ hX₀'
      (.of_forall fun X => ?_)
    rw [smoothOf_apply hf, smoothOf_apply hf']
    exact congrArg _ (hff X)
  have hn : ContDiffOn ℝ ∞ (fun X : Config k => D / ‖X‖) U := contDiffOn_const.div
    (contDiffOn_id.norm ℝ h0) fun X hX => norm_ne_zero_iff.2 (h0 X hX)
  have hn' : ContDiffOn ℝ ∞ (fun X : Config k => D / ‖X‖) U' := contDiffOn_const.div
    (contDiffOn_id.norm ℝ h0') fun X hX => norm_ne_zero_iff.2 (h0' X hX)
  have e1 : coordSeries U' (T p.2) (w.map T) = R.V := by
    rw [hV]
    refine funext fun a => key (contDiff_const.inner ℝ contDiff_id).contDiffOn
      (contDiff_const.inner ℝ contDiff_id).contDiffOn fun X => ?_
    rw [w.map_apply]
    exact T.inner_map_map _ _
  have e2 : taylorAt (w.map T) (T p.2) (smoothOf U' (κ (turn O p.1))) = R.κ := by
    rw [hκ]
    exact key (h.smooth p hp) (h.smooth _ hO) (h.turn_eq O p.1)
  have e3 : taylorAt (w.map T) (T p.2) (smoothOf U' fun X => D / ‖X‖) = C R.rate * R.r⁻¹ := by
    rw [hν]
    exact key hn hn' fun X => by rw [T.norm_map]
  have e4 : ∀ i, taylorAt (w.map T) (T p.2) (smoothOf U' fun X => 1 / ‖pos X i‖) =
      tagInverse U w p.2 (i, i) := fun i => by
    simp only [tagInverse, ite_true]
    exact key (contDiffOn_inv_norm_pos hU i) (contDiffOn_inv_norm_pos hU' i) fun X => by
      rw [pos_turn, O.norm_map]
  have e5 : ∀ i j, i < j →
      taylorAt (w.map T) (T p.2) (smoothOf U' fun X => 1 / dist (pos X i) (pos X j)) =
        tagInverse U w p.2 (i, j) := fun i j hij => by
    simp only [tagInverse, hij.ne, ite_false]
    exact key (contDiffOn_inv_dist hU i j) (contDiffOn_inv_dist hU' i j) fun X => by
      rw [pos_turn, pos_turn, O.dist_map]
  have e6 : ∀ i j, taylorAt (w.map T) (T p.2) (smoothOf U' fun X => X (i, j)) =
      R.coord (Rays.matCoord M (tagCoord w i) j) := fun i j => by
    let l : Config k →L[ℝ] ℝ :=
      (EuclideanSpace.proj (i, j)).comp (T.toContinuousLinearEquiv : Config k →L[ℝ] Config k)
    refine (key l.contDiff.contDiffOn (by fun_prop) fun X => rfl).trans ?_
    rw [taylorAt_linear hX₀, Rays.coord, hV]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (C · * _) (hM (pos (w a) i) j)
  have e7 : (fun g => (smoothMultipole mol U' g).map
      ((taylorAt (w.map T) (T p.2) : smoothRing U' →ₐ[ℂ] _) : smoothRing U' →+* _)) =
        tagPoly mol (fun i => tagInverse U w p.2 (i, i)) (fun i j => tagInverse U w p.2 (i, j))
          fun i j => R.coord (Rays.matCoord M (tagCoord w i) j) := funext fun g => by
    rw [smoothMultipole, map_tagPoly]
    simp only [e4, e6]
    exact tagPoly_congr e5 g
  refine ⟨_, a, A, (tagExponent mol 1 D (turn O p.2) : ℝ), g, (hb.leading _ hO).1,
    hb.zero 0 0 0 _ hO, ha, haA, ?_⟩
  rw [← e1, ← e2, ← e3, ← e7]
  exact hA

/-- The inverse of a distance, as a series. -/
theorem sq_taylorAt_inverse {l : Config k →L[ℝ] R3} (hl : ∀ X ∈ h.slice hp, l X ≠ 0)
    {c : Fin 3 → Fin d → ℂ} (hc : ∀ j a, c j a = l (w a) j) :
    taylorAt w p.2 (smoothOf (h.slice hp) fun X => 1 / ‖l X‖) ^ 2 * ∑ j, R.coord (c j) ^ 2 = 1 := by
  let U := h.slice hp
  have hX₀ : p.2 ∈ U := hp
  have hn : ContDiffOn ℝ ∞ (fun X => 1 / ‖l X‖) U := contDiffOn_const.div
    (l.contDiff.contDiffOn.norm ℝ hl) fun X hX => norm_ne_zero_iff.2 (hl X hX)
  let L : Fin 3 → Config k →L[ℝ] ℝ := fun j => (EuclideanSpace.proj j).comp l
  have h1 : ∀ j, R.coord (c j) = taylorAt w p.2 (smoothOf U (L j)) := fun j => by
    rw [taylorAt_linear hX₀, Rays.coord, hV]
    exact Finset.sum_congr rfl fun a _ => by rw [hc]; rfl
  simp only [h1, ← map_pow, ← map_sum, ← map_mul]
  refine (taylorAt_congr hX₀ (g := 1) fun X hX => ?_).trans (map_one _)
  refine (map_mul (valueAt X) _ _).trans ?_
  rw [map_sum]
  change (smoothOf U fun X => 1 / ‖l X‖).1 X ^ 2 * ∑ j, (smoothOf U (L j)).1 X ^ 2 = 1
  have h2 : ∀ j, (smoothOf U (L j)).1 X = (l X j : ℂ) := fun j =>
    smoothOf_apply (L j).contDiff.contDiffOn X
  simp only [h2]
  rw [smoothOf_apply hn]
  have h3 : (1 / ‖l X‖) ^ 2 * ∑ j, l X j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← mul_pow,
      one_div_mul_cancel (norm_ne_zero_iff.2 (hl X hX)), one_pow]
  exact_mod_cast h3

theorem IsSolutionFamily.tagInverse_sq {O : R3 ≃ₗᵢ[ℝ] R3} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ (x : R3) j, (O x j : ℂ) = ∑ l, M j l * x l) (q : Fin k × Fin k) :
    tagInverse (h.slice hp) w p.2 q ^ 2 *
      ∑ j, R.coord (Rays.pairCoord (fun i => Rays.matCoord M (tagCoord w i)) q j) ^ 2 = 1 := by
  have hU : ∀ X ∈ h.slice hp, IsSeparated X := (h.cone p hp).separated
  let l : Fin k → Config k →L[ℝ] R3 := fun i =>
    (O.toContinuousLinearEquiv : R3 →L[ℝ] R3).comp (posL i)
  have hl : ∀ i j a, Rays.matCoord M (tagCoord w i) j a = l i (w a) j := fun i j a =>
    (hM (pos (w a) i) j).symm
  by_cases hq : q.1 = q.2
  · have h1 := sq_taylorAt_inverse h hp hV (l := l q.1) (c := Rays.matCoord M (tagCoord w q.1))
      (fun X hX h0 => (hU X hX).1 q.1 (O.map_eq_zero_iff.1 h0)) (hl q.1)
    simp only [Rays.pairCoord, tagInverse, hq, ite_true] at h1 ⊢
    convert h1 using 7
    exact (O.norm_map _).symm
  · have h1 := sq_taylorAt_inverse h hp hV (l := l q.1 - l q.2)
      (c := Rays.matCoord M (tagCoord w q.1) - Rays.matCoord M (tagCoord w q.2))
      (fun X hX h0 => (hU X hX).2 hq (O.injective (sub_eq_zero.1 h0))) fun j a => by
        rw [Pi.sub_apply, Pi.sub_apply, hl, hl, ← Complex.ofReal_sub]
        rfl
    simp only [Rays.pairCoord, tagInverse, hq, ite_false] at h1 ⊢
    convert h1 using 7
    exact (O.dist_map _ _).symm.trans (dist_eq_norm _ _)

end Rotated

end MolecularGround
