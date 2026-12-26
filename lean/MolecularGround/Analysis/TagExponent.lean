module

public import MolecularGround.Analysis.Multipoles

/-!
# The exponent of the electrons that leave

The exponent `tagExponent` is smooth and homogeneous of degree zero. It is chosen such that the
part of order one of `tagOperator`, applied to a term `|X|^{p-γ} b(log |X|, X)` of a series, is
`D|X|^{-1} |X|^{p-γ} (p b + ∂b/∂l)`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {k q : ℕ} {mol : Molecule} {D : ℝ} {𝒞 : Set (Config k)}

lemma IsDirectionCone.isOpenCone (h𝒞 : IsDirectionCone 𝒞) (hk : 1 ≤ k) : IsOpenCone 𝒞 where
  isOpen := h𝒞.isOpen
  smul_mem := h𝒞.smul_mem
  ne_zero X hX h0 := (h𝒞.separated X hX).1 ⟨0, hk⟩ (by simp [h0, pos_zero])

lemma multipole_zero (x z : R3) : multipole 0 x z = 1 / ‖x‖ := by
  simp [multipole]

/-- The exponent and the leading part of the Coulomb energy. -/
lemma tagMultipole_zero (hD : D ≠ 0) {X : Config k} (hX : X ≠ 0) (y : Fin q → R3) :
    mol.tagMultipole 0 X y = D / ‖X‖ * (tagExponent mol q D X - (3 * (k : ℝ) - 1) / 2) := by
  have hr : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have h1 : ∑ i, (∑ j, multipole 0 (pos X i) (y j) -
      ∑ a, mol.charge a * multipole 0 (pos X i) (mol.position a)) =
      -(mol.totalCharge - q) * ∑ i, 1 / ‖pos X i‖ := by
    simp only [multipole_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, Molecule.totalCharge, ← sub_mul, ← Finset.mul_sum]
    ring
  rw [Molecule.tagMultipole, h1, ite_eq_left rfl, tagExponent]
  field_simp
  ring

/-- The exponent is smooth and depends only on the direction. -/
lemma isConeExponent_tagExponent (mol : Molecule) (q : ℕ) (D : ℝ) (h𝒞 : IsDirectionCone 𝒞)
    (hk : 1 ≤ k) : IsConeExponent 𝒞 (tagExponent mol q D) where
  cone := h𝒞.isOpenCone hk
  smooth := by
    have h1 : ∀ i, ContDiffOn ℝ ∞ (fun X : Config k => 1 / ‖pos X i‖) 𝒞 := fun i X hX =>
      (contDiffAt_const.div (((posL i).contDiff.contDiffAt (x := X)).norm ℝ
        ((h𝒞.separated X hX).1 i)) (norm_ne_zero_iff.2 ((h𝒞.separated X hX).1 i))).contDiffWithinAt
    have h2 : ∀ i j, ContDiffOn ℝ ∞ (fun X : Config k =>
        if i < j then 1 / dist (pos X i) (pos X j) else 0) 𝒞 := fun i j => by
      split_ifs with hij
      · intro X hX
        have h3 : pos X i - pos X j ≠ 0 := sub_ne_zero.2 ((h𝒞.separated X hX).2 hij.ne)
        simp only [dist_eq_norm]
        exact (contDiffAt_const.div ((((posL i).contDiff.contDiffAt (x := X)).sub
          ((posL j).contDiff.contDiffAt (x := X))).norm ℝ h3)
          (norm_ne_zero_iff.2 h3)).contDiffWithinAt
      · exact contDiffOn_const
    exact contDiffOn_const.add (((h𝒞.isOpenCone hk).contDiffOn_norm.div_const D).mul
      ((contDiffOn_const.mul (ContDiffOn.sum fun i _ => h1 i)).add
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => h2 i j)))
  degree l X _ := by
    have hl : Real.exp l ≠ 0 := (Real.exp_pos l).ne'
    have h1 : ∀ i j, (if i < j then 1 / dist (pos (Real.exp l • X) i) (pos (Real.exp l • X) j)
        else 0) = (Real.exp l)⁻¹ * if i < j then 1 / dist (pos X i) (pos X j) else 0 := by
      intro i j
      split_ifs
      · rw [pos_smul, pos_smul, dist_smul₀, Real.norm_of_nonneg (Real.exp_pos l).le]
        field_simp
      · rw [mul_zero]
    have h2 : ∀ i, 1 / ‖pos (Real.exp l • X) i‖ = (Real.exp l)⁻¹ * (1 / ‖pos X i‖) := fun i => by
      rw [pos_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le]
      field_simp
    rw [zero_mul, Real.exp_zero, one_smul]
    simp only [tagExponent, h1, h2, ← Finset.mul_sum, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos l).le]
    field_simp

/-- The operators of the tags at `X` see only the function near `X`. -/
lemma tagOperator_congr {p : ℕ} {y : Fin q → R3} {f g : Config k → ℂ} {X : Config k}
    (h : f =ᶠ[𝓝 X] g) : mol.tagOperator D p y f X = mol.tagOperator D p y g X := by
  simp only [Molecule.tagOperator, h.eq_of_nhds, h.fderiv_eq,
    (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]

/-- The part of order one of the operator, on one term of a series. -/
lemma tagOperator_one_seriesTerm (hD : D ≠ 0) (h𝒞 : IsDirectionCone 𝒞) (hk : 1 ≤ k)
    {b : ℝ → Config k → ℂ} {b' : ℂ} {p : ℤ} {l : ℝ} {X : Config k} (hX : X ∈ 𝒞)
    (hdiff : DifferentiableAt ℝ (seriesTerm (tagExponent mol q D) p b l) X)
    (hhom : ∀ t : ℝ, 0 < t → b (l + Real.log ‖t • X‖) (t • X) = b (l + Real.log ‖t • X‖) X)
    (hb : HasDerivAt (fun l => b l X) b' (l + Real.log ‖X‖)) (y : Fin q → R3) :
    mol.tagOperator D 1 y (seriesTerm (tagExponent mol q D) p b l) X =
      (D / ‖X‖ * (Real.exp (-(l * tagExponent mol q D X)) * ‖X‖ ^ (p - tagExponent mol q D X))) •
        ((p : ℝ) • b (l + Real.log ‖X‖) X + b') := by
  have hγ := isConeExponent_tagExponent mol q D h𝒞 hk
  have hX0 : X ≠ 0 := hγ.cone.ne_zero X hX
  have hr : 0 < ‖X‖ := norm_pos_iff.2 hX0
  set γ := tagExponent mol q D with hγdef
  set f := seriesTerm γ p b l with hf
  -- The derivative in the direction of `X`.
  have h1 : fderiv ℝ f X X = (Real.exp (-(l * γ X)) * ‖X‖ ^ (p - γ X)) •
      ((p - γ X) • b (l + Real.log ‖X‖) X + b') := by
    have h2 : HasDerivAt (fun t : ℝ => Real.exp t • X) X 0 := by
      simpa using (Real.hasDerivAt_exp 0).smul_const X
    have h3 : HasDerivAt (fun t : ℝ => f (Real.exp t • X)) (fderiv ℝ f X X) 0 := by
      have h4 : HasFDerivAt f (fderiv ℝ f X) (Real.exp 0 • X) := by
        rw [Real.exp_zero, one_smul]
        exact hdiff.hasFDerivAt
      exact h4.comp_hasDerivAt (0 : ℝ) h2
    have h5 : (fun t : ℝ => f (Real.exp t • X)) = fun t => (Real.exp (-(l * γ X)) *
        (‖X‖ ^ (p - γ X) * Real.exp ((p - γ X) * t))) • b (l + Real.log ‖X‖ + t) X := by
      ext t
      have h6 : γ (Real.exp t • X) = γ X := by
        rw [hγ.degree t X hX, zero_mul, Real.exp_zero, one_smul]
      have h7 : ‖Real.exp t • X‖ = Real.exp t * ‖X‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
      rw [hf, seriesTerm, hhom _ (Real.exp_pos t), h6, h7,
        Real.mul_rpow (Real.exp_pos t).le hr.le, Real.log_mul (Real.exp_pos t).ne' hr.ne',
        Real.log_exp, ← Real.exp_mul, mul_comm (Real.exp _) (‖X‖ ^ _), mul_comm t]
      congr 2
      ring
    have h8 : HasDerivAt (fun t : ℝ => b (l + Real.log ‖X‖ + t) X) b' 0 := by
      have h9 : HasDerivAt (fun l => b l X) b' (l + Real.log ‖X‖ + 0) := by rwa [add_zero]
      simpa using h9.comp_const_add (l + Real.log ‖X‖) 0
    have h10 : HasDerivAt (fun t : ℝ => Real.exp (-(l * γ X)) *
        (‖X‖ ^ (p - γ X) * Real.exp ((p - γ X) * t)))
        (Real.exp (-(l * γ X)) * (‖X‖ ^ (p - γ X) * (p - γ X))) 0 := by
      have h11 : HasDerivAt (fun t : ℝ => Real.exp ((p - γ X) * t)) (p - γ X) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (p - γ X)).exp
      exact (h11.const_mul _).const_mul _
    have h12 := (h10.smul h8).congr_of_eventuallyEq
      (f₁ := fun t : ℝ => f (Real.exp t • X)) (.of_forall (congrFun h5))
    rw [h3.unique h12]
    simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
    module
  have h2 : f X = (Real.exp (-(l * γ X)) * ‖X‖ ^ (p - γ X)) • b (l + Real.log ‖X‖) X := rfl
  rw [Molecule.tagOperator, Nat.sub_self, tagMultipole_zero hD hX0, ite_eq_left rfl,
    ite_eq_right (by norm_num), sub_zero, h1, h2, ← hγdef]
  generalize Real.exp (-(l * γ X)) * ‖X‖ ^ (p - γ X) = c
  match_scalars
  · field_simp
    ring
  · field_simp

end MolecularGround
