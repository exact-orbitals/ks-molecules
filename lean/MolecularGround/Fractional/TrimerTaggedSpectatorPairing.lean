module

public import MolecularGround.Fractional.TrimerLocalIonicForm
public import MolecularGround.Analysis.ExteriorEstimate
public import MolecularGround.Fractional.TrimerTaggedFiber

/-! Spectator integration by parts identifies the directional Laplacian
of the tagged error with the physical ionic form and its residual. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem spectatorTag_memLp {n : ℕ} {mol : Molecule} (X : Config 1)
    {U : Config n → ℂ} {G : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient U G) :
    MemLp (fun y => mol.tagEnergy X y • U y) 2 volume := by
  let R (j : Fin n) : Config n → ℂ := fun y => ‖pos y j - pos X 0‖⁻¹ • U y
  let a : ℝ := -(∑ i, mol.charge i * (1 / ‖pos X 0 - mol.position i‖))
  have hR (j : Fin n) : MemLp (R j) 2 volume :=
    by simpa only [R, posL_apply] using (h.hardy (isRelative_posL j) (pos X 0)).1
  refine ((memLp_finsetSum Finset.univ (fun j _ => hR j)).add (h.memLp.const_smul a)).ae_eq
    (ae_of_all _ fun y => ?_)
  simp only [R, a, Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, lt_self_iff_false, ite_false, add_zero, one_div,
    Pi.add_apply, Pi.smul_apply]
  simp_rw [norm_sub_rev (pos y _) (pos X 0)]
  rw [← Finset.sum_smul, ← add_smul, sub_eq_add_neg]

/-- The exact spectator differential applied to the error, before adding the
tagged trial residual. -/
def spectatorDifferential {n : ℕ} (mol : Molecule) (X : Config 1) (E : ℝ)
    (u l : Config n → ℂ) (y : Config n) : ℂ :=
  -l y + (2 * (mol.coulombEnergy y + mol.tagEnergy X y - E)) • u y

theorem spectatorDifferential_memLp {n : ℕ} {mol : Molecule} (X : Config 1) (E : ℝ)
    {u l : Config n → ℂ} {G : Fin n × Fin 3 → Config n → ℂ}
    (hu : HasH2Laplacian u G l) : MemLp (spectatorDifferential mol X E u l) 2 volume := by
  have hV := (hu.hasH1Gradient.memLp_coulombEnergy_smul (mol := mol)).add
    (spectatorTag_memLp (mol := mol) X hu.hasH1Gradient)
  refine hu.memLp_laplacian.neg.add ((hV.sub (hu.hasH1Gradient.memLp.const_smul E)).const_smul (2 : ℝ))
    |>.ae_eq (.of_forall fun y => ?_)
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, spectatorDifferential,
    ← add_smul, ← sub_smul, smul_smul]

theorem spectatorDifferential_pair {n : ℕ} {mol : Molecule} (X : Config 1) (E : ℝ)
    {u l : Config n → ℂ} {G : Fin n × Fin 3 → Config n → ℂ} (hu : HasH2Laplacian u G l) :
    (∫ y, ⟪u y, spectatorDifferential mol X E u l y⟫_ℝ) =
      2 * (energyForm mol u G + (∫ y, mol.tagEnergy X y * ‖u y‖^2) -
        E * (∫ y, ‖u y‖^2)) := by
  have h := hu.hasH1Gradient
  have hTag : Integrable fun y => mol.tagEnergy X y * ‖u y‖ ^ 2 :=
    (integrable_inner_of_memLp (spectatorTag_memLp (mol := mol) X h) h.memLp).congr (.of_forall fun y => by
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])
  have hInner := integrable_inner_of_memLp h.memLp hu.memLp_laplacian
  have hV := h.integrable_coulomb mol
  have hN := h.integrable_sq
  have hK (i : Fin n × Fin 3) := h.integrable_gradient_sq i
  have hI := hu.integral_inner_gradient h
  simp only [real_inner_self_eq_norm_sq] at hI
  have hI' : -(∫ y, ⟪u y,l y⟫_ℝ) = ∑ i, ∫ y, ‖G i y‖ ^ 2 := by
    rw [hI]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun _ => real_inner_comm _ _))
  simp only [spectatorDifferential, inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hEq (y) : 2 * (mol.coulombEnergy y + mol.tagEnergy X y - E) * ‖u y‖ ^ 2 =
      2 * (mol.coulombEnergy y * ‖u y‖ ^ 2 + mol.tagEnergy X y * ‖u y‖ ^ 2 -
        E * ‖u y‖ ^ 2) := by ring
  simp_rw [hEq]
  have hPot : Integrable (fun y => mol.coulombEnergy y * ‖u y‖ ^ 2 +
      mol.tagEnergy X y * ‖u y‖ ^ 2 - E * ‖u y‖ ^ 2) :=
    (hV.add hTag).sub (hN.const_mul E)
  have hNeg : Integrable (fun y => -⟪u y,l y⟫_ℝ) := hInner.neg
  rw [integral_add hNeg (hPot.const_mul 2)]
  simp only [integral_const_mul, integral_neg]
  rw [hI']
  have hVT : Integrable (fun y => mol.coulombEnergy y * ‖u y‖ ^ 2 +
      mol.tagEnergy X y * ‖u y‖ ^ 2) := hV.add hTag
  have hE : Integrable (fun y => E * ‖u y‖ ^ 2) := hN.const_mul E
  rw [integral_sub hVT hE, integral_add hV hTag, integral_const_mul]
  unfold energyForm
  rw [integral_add h.integrable_kinetic hV, integral_const_mul, integral_finsetSum _ fun i _ => hK i]
  ring


private theorem real_inner_spin_sum {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) : ⟪x,y⟫_ℝ = ∑ i, ⟪x i,y i⟫_ℝ := by
  simp only [real_inner_eq_re_inner ℂ, PiLp.inner_apply]

/-- Convert a physical scalar form lower bound in each spin channel into the
single directional lower bound used by the inhomogeneous weak Kato theorem. -/
theorem taggedDirectionalLower {mol : Molecule} (X : Config 1) (E V S : ℝ)
    {u l r : Trimer.TaggedSpace 2}
    {U L : Spins 3 → Config 2 → ℂ} {G : Spins 3 → Fin 2 × Fin 3 → Config 2 → ℂ}
    (hu : ∀ σ, HasH2Laplacian (U σ) (G σ) (L σ))
    (hU : ∀ᵐ y, ∀ σ, u y σ = U σ y)
    (hL : ∀ᵐ y, ∀ σ, l y σ = spectatorDifferential mol X E (U σ) (L σ) y + (2 : ℝ) • r y σ)
    (hFloor : ∀ σ, V * (∫ y, ‖U σ y‖^2) ≤
      energyForm mol (U σ) (G σ) + (∫ y, mol.tagEnergy X y * ‖U σ y‖^2) -
        E * (∫ y, ‖U σ y‖^2))
    (hR : ‖r‖ ≤ S) :
    2 * (V * ‖u‖ ^ 2 - S * ‖u‖) ≤ ⟪u,l⟫_ℝ := by
  let q := l - (2 : ℝ) • r
  have hq : ∀ᵐ y, ∀ σ, q y σ = spectatorDifferential mol X E (U σ) (L σ) y := by
    filter_upwards [hL, Lp.coeFn_sub l ((2 : ℝ) • r), Lp.coeFn_smul (2 : ℝ) r] with y hy hsub hsm
    intro σ
    simp only [q,hsub,hsm,Pi.sub_apply,Pi.smul_apply,PiLp.sub_apply,PiLp.smul_apply,hy,add_sub_cancel_right]
  have hMass : ‖u‖ ^ 2 = ∑ σ, ∫ y, ‖U σ y‖ ^ 2 := by
    rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp u), ← integral_finsetSum _ (fun σ _ =>
      (hu σ).hasH1Gradient.integrable_sq)]
    apply integral_congr_ae
    filter_upwards [hU] with y hy
    simp only [EuclideanSpace.norm_sq_eq, hy]
  have hPair : ⟪u,q⟫_ℝ = ∑ σ, ∫ y, ⟪U σ y, spectatorDifferential mol X E (U σ) (L σ) y⟫_ℝ := by
    rw [L2.inner_def, ← integral_finsetSum _ (fun σ _ => integrable_inner_of_memLp
      (hu σ).hasH1Gradient.memLp (spectatorDifferential_memLp X E (hu σ)))]
    apply integral_congr_ae
    filter_upwards [hU,hq] with y h1 h2
    simp only [real_inner_spin_sum,h1,h2]
  have hF : 2 * (V * ‖u‖ ^ 2) ≤ ⟪u,q⟫_ℝ := by
    rw [hMass,hPair,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => (mul_le_mul_of_nonneg_left (hFloor σ) (by norm_num)).trans_eq
      (spectatorDifferential_pair X E (hu σ)).symm
  have hC : -(S * ‖u‖) ≤ ⟪u,r⟫_ℝ := by
    have hr := (abs_real_inner_le_norm u r).trans
      (mul_le_mul_of_nonneg_left hR (norm_nonneg u))
    rw [mul_comm (‖u‖)] at hr
    exact (neg_le_neg hr).trans (neg_abs_le _)
  have hI : ⟪u,q⟫_ℝ = ⟪u,l⟫_ℝ - 2 * ⟪u,r⟫_ℝ := by simp [q,inner_sub_right,real_inner_smul_right]
  linarith only [hF,hC,hI]

end MolecularGround.Fractional.ReciprocalCrossing
