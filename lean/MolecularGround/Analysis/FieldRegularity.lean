module

public import MolecularGround.Analysis.PairFunctions

/-!
# Solutions have all derivatives along a common shift

Let `ξ` be a test function on `ℝ³` that is zero at the nuclei. If `Δu = 2 (V - E) u`, with the
Coulomb energy `V`, then all derivatives of `u` along the fields `L_c` are in `H²`
(`HasH2Laplacian.isFieldRegular`). For `w = L_c u` solves the same equation with one more term. This
term has one derivative along the fields less than `u`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

public section

namespace MolecularGround

variable {n : ℕ} {mol : Molecule} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {ξ : R3 → ℝ}

lemma HasH2Laplacian.isSobolev {v l : Config n → F} {g : Fin n × Fin 3 → Config n → F}
    (h : HasH2Laplacian v g l) : IsSobolev 2 v := by
  obtain ⟨u, H, hu, -⟩ := h.exists_testLimit
  exact ⟨g, h.hasH1Gradient, fun p => ⟨H p, hu.hasH1Gradient_gradient p,
    fun q => (hu.second p q).memLp_limit⟩⟩

/-- **Solutions with a right-hand side.** -/
theorem HasH2Laplacian.isFieldRegular_of_source (hξ : IsTest ξ)
    (h0 : ∀ a, ξ (mol.position a) = 0) (E : ℝ) : ∀ (k : ℕ) {v r : Config n → F}
      {g : Fin n × Fin 3 → Config n → F},
      HasH2Laplacian v g (fun x => (2 * (mol.coulombEnergy x - E)) • v x + r x) →
        IsFieldRegular ξ 0 k r → IsFieldRegular ξ 2 k v
  | 0, _, _, _, h, _ => h.isSobolev
  | k + 1, v, r, g₀, h, hr => by
    have hv := isFieldRegular_of_source hξ h0 E k h hr.of_succ
    refine ⟨h.isSobolev, fun c => ?_⟩
    obtain ⟨g, hg, hg'⟩ := hv.exists_gradient hξ
    choose H hH hH' using fun p => (hg' p).exists_gradient hξ
    replace h : HasH2Laplacian v g _ := ⟨hg, h.memLp_laplacian, h.weak⟩
    -- the derivative of `v`
    set w : Config n → F := fun x => ∑ k, ξ (pos x k) • g (k, c) x
    have hw : HasField ξ c v w := hg.hasField hξ c
    have hw1 : IsFieldRegular ξ 1 k w :=
      IsFieldRegular.sum hξ _ fun i _ => (hg' (i, c)).pos_mul hξ hξ i
    obtain ⟨gw, hgw, -⟩ := hw1.isSobolev
    -- the derivative of the right-hand side
    obtain ⟨r', hr', hr''⟩ := hr.2 c
    obtain ⟨s, hs, hs'⟩ := Pole.exists_hasField_quotient (F := F) (n := n) hξ h0 c
      (IsPairFunction.const 1)
    let κ : Pole mol n → ℝ := fun p => -(2 * p.coefficient * p.rate)
    have hV : ∀ (f : Config n → F) x, (2 * (mol.coulombEnergy x - E)) • f x =
        (∑ p : Pole mol n, κ p • p.quotient (fun _ _ _ => 1) 0 x • f x) +
          (-(2 * E)) • f x := fun f x => by
      have h1 : 2 * mol.coulombEnergy x = ∑ p : Pole mol n, κ p * ‖p.map x - p.center‖⁻¹ := by
        rw [← neg_neg (2 * _), ← Pole.sum_eq, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      simp only [Pole.quotient_const_zero, smul_smul, ← Finset.sum_smul]
      rw [← h1, ← add_smul]
      ring_nf
    have hl : HasField ξ c (fun x => (2 * (mol.coulombEnergy x - E)) • v x + r x)
        fun x => ((∑ p : Pole mol n, κ p • (p.quotient s 0 x • v x +
          p.quotient (fun _ _ _ => 1) 0 x • w x)) + (-(2 * E)) • w x) + r' x := by
      simp only [hV]
      exact ((HasField.sum hξ _ fun p _ => (hs' p v w hv.isSobolev.of_succ hw1.isSobolev
        hw).const_smul (κ p)).add hξ (hw.const_smul _)).add hξ hr'
    have h1 := h.field hH hξ hw hgw hl
    -- the equation for the derivative
    let r₁ : Config n → F := fun x => (∑ p : Pole mol n, κ p • p.quotient s 0 x • v x) + (r' x +
      ∑ p : Fin n × Fin 3, (partialDeriv p.2 ξ (pos x p.1) • (H p (p.1, c) x + H (p.1, c) p x) +
        partialDeriv p.2 (partialDeriv p.2 ξ) (pos x p.1) • g (p.1, c) x))
    have h2 : HasH2Laplacian w gw fun x => (2 * (mol.coulombEnergy x - E)) • w x + r₁ x := by
      convert h1 using 2 with x
      simp only [hV w, r₁, smul_add, Finset.sum_add_distrib]
      abel
    refine ⟨w, hw, isFieldRegular_of_source hξ h0 E k h2 ?_⟩
    refine (IsFieldRegular.sum hξ _ fun p _ =>
      (hv.of_succ_left.pole_mul hξ h0 p hs).const_smul (κ p)).add hξ
        (hr''.add hξ (IsFieldRegular.sum hξ _ fun p _ => ?_))
    exact (((hH' p (p.1, c)).add hξ (hH' (p.1, c) p)).pos_mul hξ (hξ.partialDeriv p.2) p.1).add hξ
      ((hg' (p.1, c)).of_succ_left.pos_mul hξ ((hξ.partialDeriv p.2).partialDeriv p.2) p.1)

/-- **Solutions have all derivatives along the fields.** -/
theorem HasH2Laplacian.isFieldRegular (hξ : IsTest ξ) (h0 : ∀ a, ξ (mol.position a) = 0)
    {u : Config n → F} {g : Fin n × Fin 3 → Config n → F} {E : ℝ}
    (h : HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x) (k : ℕ) :
    IsFieldRegular ξ 2 k u :=
  isFieldRegular_of_source hξ h0 E k (r := fun _ => 0) (by simpa only [add_zero] using h)
    IsFieldRegular.zero

end MolecularGround
