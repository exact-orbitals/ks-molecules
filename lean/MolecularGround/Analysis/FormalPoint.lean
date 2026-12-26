module

public import MolecularGround.Analysis.Composition
public import MolecularGround.Analysis.DecayingFunctions
public import MolecularGround.Analysis.FormalOperators
public import MolecularGround.Analysis.PhaseRing
public import MolecularGround.Analysis.TagExponent
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# A formal solution at one point

The coefficients of a formal solution are smooth functions of the position `X` of the tags. Their
Taylor series at a point satisfy the same equations. The logarithm `ℓ` and the number `λ` become
elements of the ring `PhaseRing`.
-/

open MeasureTheory MvPowerSeries TopologicalSpace
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {k : ℕ} {U : Opens (Config k)}

open Classical in
/-- A real smooth function as an element of the ring of smooth functions. -/
def smoothOf (U : Opens (Config k)) (f : Config k → ℝ) : smoothRing U :=
  if h : ContDiffOn ℝ ∞ f U then
    ⟨fun X => (f X : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn h⟩ else 0

theorem smoothOf_apply {f : Config k → ℝ} (h : ContDiffOn ℝ ∞ f U) (X : Config k) :
    (smoothOf U f).1 X = f X := by
  rw [smoothOf, dite_eq_left h]

/-! ### Functions of the position of the tags -/

section Functions

theorem contDiff_pos (i : Fin k) : ContDiff ℝ ∞ fun X : Config k => pos X i :=
  contDiff_euclidean.2 fun _ => by unfold pos; fun_prop

theorem dist_pos_ne_zero {X : Config k} (hX : IsSeparated X) {i j : Fin k} (hij : i ≠ j) :
    dist (pos X i) (pos X j) ≠ 0 := dist_ne_zero.2 (hX.2 hij)

variable (hU : ∀ X ∈ U, IsSeparated X)
include hU

theorem contDiffOn_inv_norm_pos (i : Fin k) :
    ContDiffOn ℝ ∞ (fun X : Config k => 1 / ‖pos X i‖) U :=
  contDiffOn_const.div ((contDiff_pos i).contDiffOn.norm ℝ fun X hX => (hU X hX).1 i)
    fun X hX => norm_ne_zero_iff.2 ((hU X hX).1 i)

theorem contDiffOn_inv_dist (i j : Fin k) :
    ContDiffOn ℝ ∞ (fun X : Config k => 1 / dist (pos X i) (pos X j)) U := by
  by_cases hij : i = j
  · simp only [hij, dist_self, div_zero]
    exact contDiffOn_const
  · exact contDiffOn_const.div ((contDiff_pos i).contDiffOn.dist ℝ (contDiff_pos j).contDiffOn
      fun X hX => (hU X hX).2 hij) fun X hX => dist_pos_ne_zero (hU X hX) hij

end Functions

/-- The multiplication by polynomials as a linear map. -/
def mulMap : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] expDecaying →ₗ[ℂ] expDecaying where
  toFun := mulPolynomial
  map_add' p q := LinearMap.ext fun f => Subtype.ext (funext fun y => by
    change MvPolynomial.eval _ (p + q) * f.1 y = _
    rw [map_add, add_mul]
    rfl)
  map_smul' c p := LinearMap.ext fun f => Subtype.ext (funext fun y => by
    change MvPolynomial.eval _ (c • p) * f.1 y = _
    rw [MvPolynomial.smul_eval, mul_assoc]
    rfl)

variable {ι : Type*} [Fintype ι]

/-- The derivative along `X` in the coordinates of a basis. -/
theorem fderiv_apply_self (w : OrthonormalBasis ι ℝ (Config k)) (f : smoothRing U)
    {X : Config k} (hX : X ∈ U) :
    fderiv ℝ f.1 X X = ∑ a, (inner ℝ (w a) X : ℂ) * (smoothDeriv (w a) f).1 X := by
  conv_lhs => rw [← w.sum_repr X, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, w.repr_apply_apply, w.sum_repr, smoothDeriv_apply _ _ hX, Complex.real_smul]

/-- The operators of the tags at `X` for the coordinates `u` of `X₀ + ∑ u_a w_a`. -/
theorem tagOperator_eq (w : OrthonormalBasis ι ℝ (Config k)) (D : ℝ) (p : ℕ) (y : R3)
    (f : smoothRing U) {X : Config k} (hX : X ∈ U) :
    mol.tagOperator D p (fun _ : Fin 1 => y) f.1 X =
      mol.tagMultipole (p - 1) X (fun _ : Fin 1 => y) * f.1 X +
      (if p = 1 then ((D / ‖X‖ : ℝ) : ℂ) * (∑ a, (inner ℝ (w a) X : ℂ) * (smoothDeriv (w a) f).1 X +
        (((Fintype.card ι : ℂ) - 1) / 2) * f.1 X) else 0) -
      if p = 2 then (1 / 2) * ∑ a, (smoothDeriv (w a) (smoothDeriv (w a) f)).1 X else 0 := by
  have h2 : Δ f.1 X = ∑ a, (smoothDeriv (w a) (smoothDeriv (w a) f)).1 X := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f.1 w]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smoothDeriv_smoothDeriv_apply _ _ _ hX, iteratedFDeriv_two_apply]
    rfl
  have h3 : Fintype.card ι = k * 3 := by
    rw [← Module.finrank_eq_card_basis w.toBasis]
    simp
  rw [Molecule.tagOperator, fderiv_apply_self w f hX, h2, h3]
  congr 1
  · congr 1
    split_ifs
    · simp only [Complex.real_smul]
      push_cast
      ring
    · rfl
  · split_ifs
    · rw [Complex.real_smul]
      push_cast
      rfl
    · rfl

/-- The equation at one position of the tags. -/
theorem IsReducedPair.eq_of_integral {P S : expDecaying →ₗ[ℂ] expDecaying} {b : ℝ}
    (hP : IsReducedPair mol b P S) {u G : expDecaying}
    (h : ∀ η : R3 → ℝ, IsTest η →
      ∫ y, ((mol.oneElectron η y - b * η y) • u.1 y + η y • G.1 y) = 0) :
    u - P u + (P + S) G = 0 := by
  have h1 : IsWeakSolution mol b u.1 (-G).1 := by
    rw [MolecularGround.isWeakSolution_iff (memLp_of_mem_expDecaying u.2)
      (memLp_of_mem_expDecaying (-G).2)]
    intro η hη
    have h2 := h η hη
    have h3 : MemLp (fun y => mol.oneElectron η y - b * η y) 2 volume := by
      simpa [sub_eq_add_neg] using hη.memLp_oneElectron mol (-b)
    rw [integral_add (L2Limit.integrable_smul h3 (memLp_of_mem_expDecaying u.2))
      (L2Limit.integrable_smul hη.memLp (memLp_of_mem_expDecaying G.2)),
      add_eq_zero_iff_eq_neg] at h2
    rw [h2, ← integral_neg]
    exact integral_congr_ae (.of_forall fun y => (smul_neg _ _).symm)
  rw [(hP.isWeakSolution_iff _ _).1 h1, map_neg, map_neg, LinearMap.add_apply]
  abel

/-- The value of a function at `y`. -/
def evalFun (y : R3) : Module.Dual ℂ expDecaying := LinearMap.proj y ∘ₗ expDecaying.subtype

/-- The multipoles as polynomials in `y` with smooth functions of `X` as coefficients. -/
def smoothMultipole (mol : Molecule) (U : Opens (Config k)) (h : ℕ) :
    MvPolynomial (Fin 3) (smoothRing U) :=
  tagPoly mol (fun i => smoothOf U fun X => 1 / ‖pos X i‖)
    (fun i j => smoothOf U fun X => 1 / dist (pos X i) (pos X j))
    (fun i j => smoothOf U fun X => X (i, j)) h

/-- The operators of the tags at `X`, applied to a function with values in `expDecaying`. -/
theorem tagOperator_evalFun (hU : ∀ X ∈ U, IsSeparated X)
    (w : OrthonormalBasis ι ℝ (Config k)) (D : ℝ)
    (hν : ContDiffOn ℝ ∞ (fun X : Config k => D / ‖X‖) U) (p : ℕ) (y : R3)
    {Φ : Module.Dual ℂ expDecaying → smoothRing U} {X : Config k} (hX : X ∈ U)
    (hΦ : IsVector fun ψ => valueAt X (Φ ψ)) :
    mol.tagOperator D p (fun _ : Fin 1 => y) (Φ (evalFun y)).1 X =
      valueAt X (tagOp mulMap (smoothMultipole mol U) (fun a => smoothDeriv (w a))
        (smoothOf U fun X => D / ‖X‖) (fun a => smoothOf U fun X => inner ℝ (w a) X) p Φ
        (evalFun y)) := by
  obtain ⟨v, hv⟩ := hΦ
  have h1 : valueAt X (polyAct mulMap (smoothMultipole mol U (p - 1)) Φ (evalFun y)) =
      mol.tagMultipole (p - 1) X (fun _ : Fin 1 => y) * valueAt X (Φ (evalFun y)) := by
    have h2 : (smoothMultipole mol U (p - 1)).map (valueAt X).toRingHom =
        tagPoly mol (fun i => ((1 / ‖pos X i‖ : ℝ) : ℂ))
          (fun i j => ((1 / dist (pos X i) (pos X j) : ℝ) : ℂ)) (fun i j => (X (i, j) : ℂ))
          (p - 1) := by
      refine (map_tagPoly mol (valueAt X) _ _ _ _).trans ?_
      congr 1
      · exact funext fun i => smoothOf_apply (contDiffOn_inv_norm_pos hU i) X
      · exact funext₂ fun i j => smoothOf_apply (contDiffOn_inv_dist hU i j) X
      · exact funext₂ fun i j => smoothOf_apply (by fun_prop) X
    refine (map_polyAct (f := (valueAt X : smoothRing U →ₐ[ℂ] ℂ).toRingHom.toAddMonoidHom)
      (g := (valueAt X : smoothRing U →ₐ[ℂ] ℂ).toRingHom) (map_mul (valueAt X)) _ _ _).trans ?_
    rw [h2, ← eval_tagPoly mol (hU X hX).1]
    change polyAct mulMap _ (fun ψ => valueAt X (Φ ψ)) (evalFun y) = _
    rw [funext hv, polyAct_complex]
    exact congrArg (_ * ·) (hv (evalFun y)).symm
  have h3 : valueAt X (smoothOf U fun X => D / ‖X‖) = ((D / ‖X‖ : ℝ) : ℂ) := smoothOf_apply hν X
  have h4 : ∀ a, valueAt X (smoothOf U fun X => inner ℝ (w a) X) = ((inner ℝ (w a) X : ℝ) : ℂ) :=
    fun a => smoothOf_apply (contDiff_const.inner ℝ contDiff_id).contDiffOn X
  rw [tagOperator_eq w D p y _ hX, tagOp, map_sub, map_add, h1]
  congr 1
  · congr 1
    split_ifs
    · rw [map_mul, map_add, map_sum, map_mul, h3, AlgHom.commutes]
      simp only [map_mul, h4]
      rfl
    · exact (map_zero _).symm
  · split_ifs
    · rw [map_mul, map_sum, AlgHom.commutes]
      rfl
    · exact (map_zero _).symm

/-- **The equation as an equation of smooth functions of `X`**, after division by a factor `ε` with
the logarithmic derivatives `q`. -/
theorem smooth_equation {P S : expDecaying →ₗ[ℂ] expDecaying} {b D : ℝ}
    (hP : IsReducedPair mol b P S)
    (hU : ∀ X ∈ U, IsSeparated X) (hν : ContDiffOn ℝ ∞ (fun X : Config k => D / ‖X‖) U)
    (w : OrthonormalBasis ι ℝ (Config k)) {ε : smoothRing U}
    {q : ι → smoothRing U} (hq : ∀ a, smoothDeriv (w a) ε = q a * ε)
    {J : ℕ} {Φ : ℕ → Module.Dual ℂ expDecaying → smoothRing U} {X : Config k} (hX : X ∈ U)
    (hε : ε.1 X ≠ 0) (hΦ : ∀ i, IsVector fun ψ => valueAt X (Φ i ψ))
    (hΦ1 : ∀ i a, IsVector fun ψ => valueAt X (smoothDeriv (w a) (Φ i ψ)))
    (hΦ2 : ∀ i a, IsVector fun ψ => valueAt X (smoothDeriv (w a) (smoothDeriv (w a) (Φ i ψ))))
    (h : ∀ η : R3 → ℝ, IsTest η → ∫ y, ((mol.oneElectron η y - b * η y) •
      (ε * Φ J (evalFun y)).1 X + η y • ∑ i ∈ Finset.range J,
        mol.tagOperator D (J - i) (fun _ : Fin 1 => y) (ε * Φ i (evalFun y)).1 X) = 0)
    (ψ : Module.Dual ℂ expDecaying) :
    valueAt X (Φ J ψ - Φ J (ψ ∘ₗ P) + ∑ i ∈ Finset.range J, tagOp mulMap (smoothMultipole mol U)
      (fun a z => smoothDeriv (w a) z + q a * z) (smoothOf U fun X => D / ‖X‖)
      (fun a => smoothOf U fun X => inner ℝ (w a) X) (J - i) (Φ i) (ψ ∘ₗ (P + S))) = 0 := by
  let d : ι → smoothRing U → smoothRing U := fun a z => smoothDeriv (w a) z + q a * z
  have hd : ∀ i a, IsVector fun ψ => valueAt X (d a (Φ i ψ)) := fun i a => by
    simp only [d, map_add, map_mul]
    exact (hΦ1 i a).add ((hΦ i).mul_left _)
  have hd2 : ∀ i a, IsVector fun ψ => valueAt X (d a (d a (Φ i ψ))) := fun i a => by
    simp only [d, map_add, map_mul, smoothDeriv_mul]
    exact ((hΦ2 i a).add (((hΦ i).mul_left _).add ((hΦ1 i a).mul_left _))).add
      (((hΦ1 i a).add ((hΦ i).mul_left _)).mul_left _)
  choose v hv using fun i => IsVector.tagOp (B := mulMap) (valueAt X) (smoothMultipole mol U) d
    (smoothOf U fun X => D / ‖X‖) (fun a => smoothOf U fun X => inner ℝ (w a) X) (J - i) (hΦ i)
    (hd i) (hd2 i)
  obtain ⟨u, hu⟩ := hΦ J
  have h1 : ∀ i y, mol.tagOperator D (J - i) (fun _ : Fin 1 => y) (ε * Φ i (evalFun y)).1 X =
      ε.1 X * (v i).1 y := fun i y => by
    refine (tagOperator_evalFun (Φ := fun ψ => ε * Φ i ψ) hU w D hν (J - i) y hX ?_).trans ?_
    · simp only [map_mul]
      exact (hΦ i).mul_left _
    · have h2 := map_tagOp (B := mulMap) (f := AddMonoidHom.mulLeft ε)
        (g := AlgHom.id ℂ (smoothRing U)) (d := d) (d' := fun a => smoothDeriv (w a))
        (fun a b => mul_left_comm _ _ _) (fun a z => by
          change ε * (smoothDeriv (w a) z + q a * z) = smoothDeriv (w a) (ε * z)
          rw [smoothDeriv_mul, hq]
          ring) (smoothMultipole mol U) (smoothOf U fun X => D / ‖X‖)
        (fun a => smoothOf U fun X => inner ℝ (w a) X) (J - i) (Φ i) (evalFun y)
      have h3 : (fun h => (smoothMultipole mol U h).map
          (AlgHom.id ℂ (smoothRing U) : smoothRing U →+* smoothRing U)) = smoothMultipole mol U :=
        funext fun h => MvPolynomial.map_id _
      rw [h3] at h2
      refine (congrArg (valueAt X) h2.symm).trans ((map_mul (valueAt X) _ _).trans ?_)
      exact congrArg (ε.1 X * ·) (hv i (evalFun y))
  have h2 : u - P u + (P + S) (∑ i ∈ Finset.range J, v i) = 0 := by
    refine hP.eq_of_integral fun η hη => ?_
    have h3 : ε.1 X * ∫ y, ((mol.oneElectron η y - b * η y) • u.1 y +
        η y • (∑ i ∈ Finset.range J, v i).1 y) = 0 := by
      rw [← integral_const_mul, ← h η hη]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have h4 : (ε * Φ J (evalFun y)).1 X = ε.1 X * u.1 y :=
        congrArg (ε.1 X * ·) (hu (evalFun y))
      have h5 : (∑ i ∈ Finset.range J, v i).1 y = ∑ i ∈ Finset.range J, (v i).1 y :=
        map_sum (evalFun y) _ _
      simp only [h1, h4, h5, ← Finset.mul_sum, Complex.real_smul]
      ring
    exact (mul_eq_zero.1 h3).resolve_left hε
  have h3 := congrArg ψ h2
  rw [map_zero, map_add, map_sub, map_sum, map_sum] at h3
  rw [map_add, map_sub, map_sum, ← h3]
  exact congrArg₂ _ (congrArg₂ _ (hu ψ) (hu _)) (Finset.sum_congr rfl fun i _ => hv i _)

end MolecularGround
