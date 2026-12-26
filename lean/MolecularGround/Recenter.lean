module

public import MolecularGround.Eigenvectors

/-!
# Moving a point to the origin

Moving the nuclei and all electrons by the same vector turns localized eigenvectors into localized
eigenvectors with the same energy, and a zero at `p` into a zero at the origin.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

public section

namespace MolecularGround

section Translation

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]

lemma memLp_translate {f : EuclideanSpace ℝ ι → F} (hf : MemLp f 2 volume)
    (a : EuclideanSpace ℝ ι) : MemLp (fun x => f (x + a)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume a)

variable [NormedSpace ℝ F]

lemma IsTest.translate {f : EuclideanSpace ℝ ι → F} (hf : IsTest f) (a : EuclideanSpace ℝ ι) :
    IsTest fun x => f (x + a) where
  smooth := hf.smooth.comp (contDiff_id.add contDiff_const)
  compact := hf.compact.comp_homeomorph (Homeomorph.addRight a)

lemma laplacian_translate (f : EuclideanSpace ℝ ι → F) (a x : EuclideanSpace ℝ ι) :
    Δ (fun y => f (y + a)) x = Δ f (x + a) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun ι ℝ), iteratedFDeriv_comp_add_right]

lemma HasH1Gradient.translate [DecidableEq ι] {f : EuclideanSpace ℝ ι → F}
    {g : ι → EuclideanSpace ℝ ι → F}
    (h : HasH1Gradient f g) (a : EuclideanSpace ℝ ι) :
    HasH1Gradient (fun x => f (x + a)) fun i x => g i (x + a) where
  memLp := memLp_translate h.memLp a
  memLp_gradient i := memLp_translate (h.memLp_gradient i) a
  weak η hη i := by
    have h1 := h.weak _ (hη.translate (-a)) i
    rw [← integral_add_right_eq_self _ a,
      ← integral_add_right_eq_self (fun x => η (x + -a) • g i x) a] at h1
    simpa [partialDeriv, fderiv_comp_add_right, add_assoc] using h1

end Translation

/-- The vector that moves every electron by `p`. -/
def diagonal {n : ℕ} (p : R3) : Config n := WithLp.toLp 2 fun q => p q.2

lemma pos_add_diagonal {n : ℕ} (x : Config n) (p : R3) (j : Fin n) :
    pos (x + diagonal p) j = pos x j + p := by
  ext a
  simp [pos, diagonal]

lemma permute_add_diagonal {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n) (p : R3) :
    permute π (x + diagonal p) = permute π x + diagonal p := by
  ext q
  simp [permute, diagonal]

lemma coulombEnergy_recenter (mol : Molecule) {n : ℕ} (x : Config n) (p : R3) :
    (mol.recenter p).coulombEnergy x = mol.coulombEnergy (x + diagonal p) := by
  have h : ∀ (y : R3) (a : Fin mol.numNuclei),
      dist y (mol.position a - p) = dist (y + p) (mol.position a) := fun y a => by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  simp only [Molecule.coulombEnergy, Molecule.potential, pos_add_diagonal, dist_add_right]
  congr 1
  simp only [Molecule.recenter, h]
  rfl

/-- Moving `p` to the origin turns a localized solution into a localized solution. -/
theorem IsLocalizedSolution.recenter {mol : Molecule} {n : ℕ} {E : ℝ} {w : Config n → ℂ}
    (h : IsLocalizedSolution mol E w) (p : R3) :
    IsLocalizedSolution (mol.recenter p) E fun x => w (x + diagonal p) where
  memH1 := let ⟨_, hg⟩ := h.memH1; ⟨_, hg.translate _⟩
  equation η hη := by
    have h1 := h.equation _ (hη.translate (-diagonal p))
    rw [← integral_add_right_eq_self _ (diagonal p)] at h1
    simpa [Molecule.hamiltonian, laplacian_translate, coulombEnergy_recenter, add_assoc] using h1
  decay := by
    obtain ⟨b, hb, hd⟩ := h.decay
    refine ⟨b, hb, ((memLp_translate hd (diagonal p)).const_smul
      (Real.exp (b * ‖diagonal (n := n) p‖))).mono ?_ (ae_of_all _ fun x => ?_)⟩
    · obtain ⟨g, hg⟩ := h.memH1
      exact (by fun_prop : Continuous fun x : Config n =>
        Real.exp (b * ‖x‖)).aestronglyMeasurable.smul
          (memLp_translate hg.memLp _).aestronglyMeasurable
    · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc,
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := norm_sub_le (x + diagonal p) (diagonal p)
      rw [add_sub_cancel_right] at this
      nlinarith

/-- Moving `p` to the origin turns a localized eigenvector into a localized eigenvector. -/
theorem IsLocalizedEigenvector.recenter {mol : Molecule} {n : ℕ} {E : ℝ}
    {Ψ : Spins n → Config n → ℂ} (h : IsLocalizedEigenvector mol E Ψ) (p : R3) :
    IsLocalizedEigenvector (mol.recenter p) E fun σ x => Ψ σ (x + diagonal p) where
  ne_zero := by
    obtain ⟨σ, hσ⟩ := h.ne_zero
    refine ⟨σ, fun h0 => hσ ?_⟩
    have := (measurePreserving_add_right volume
      (-diagonal (n := n) p)).quasiMeasurePreserving.ae_eq_comp h0
    simp only [Function.comp_def, neg_add_cancel_right] at this
    exact this
  antisymmetric π σ := by
    have := (measurePreserving_add_right volume (diagonal (n := n) p)).quasiMeasurePreserving.ae
      (h.antisymmetric π σ)
    simpa only [permute_add_diagonal] using this
  solution σ := (h.solution σ).recenter p

/-- Moving `p` to the origin moves a zero at `p` to the origin. -/
theorem VanishesAt.recenter {n : ℕ} {Ψ : Spins n → Config n → ℂ} {p : R3} (h : VanishesAt p Ψ) :
    VanishesAt 0 fun σ x => Ψ σ (x + diagonal p) := by
  intro σ j
  refine (h σ j).congr fun r => ?_
  congr 1
  have hm : ∀ q : R3, MeasurableSet {x : Config n | dist (pos x j) q < r} := fun q => by
    have : Continuous fun x : Config n => pos x j := by unfold pos; fun_prop
    exact (isOpen_lt (this.dist continuous_const) continuous_const).measurableSet
  rw [← integral_indicator (hm p), ← integral_indicator (hm 0),
    ← integral_add_right_eq_self _ (diagonal p)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Set.indicator, pos_add_diagonal, dist_eq_norm]

end MolecularGround
