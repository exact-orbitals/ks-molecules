module

public import MolecularGround.Fractional.TrimerOddOrbitals

/-! A real zero-gauge inverse with more than two particles has a unique
filled lowest coordinate below zero, without an odd-occupation premise. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace SolvesLocalPotentialEquations

variable {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
  {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}

private theorem signed_pos_of_ball_lower {u : R3 → ℝ}
    (h : ∀ R : ℝ, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ u x) : ∀ᵐ x, 0 < u x := by
  choose m hm hball using fun n : ℕ => h n
  filter_upwards [ae_all_iff.2 hball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact (hm n).trans_le (hx n hn)

/-- At mass above two, the positive lowest coordinate is strictly below the
Fermi level and hence fully occupied. Below four, it is the only full line. -/
theorem exists_filled_negativeLowest (h : SolvesLocalPotentialEquations ρ v X T d F ε)
    (hρ : Continuous ρ) (hN : 2 < N) (hN' : N < 4)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) :
    ∃ (i : ℕ) (c : ℝ), X.occupation i = 2 ∧ ε i < 0 ∧
      (∀ j, X.occupation j = 2 → j = i) ∧ (c = 1 ∨ c = -1) ∧
      (∀ᵐ x, c * X.orbital i x = ‖X.orbital i x‖) ∧
      ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ c * X.orbital i x := by
  obtain ⟨i, c, hi, hε, hmin, hc, hsign, hpos⟩ := h.exists_positive_signed_lowest hρ (by linarith) hvb
  have hε' : ε i < 0 := by
    by_contra! hnonneg
    have hz (j : ℕ) (hj : X.occupation j ≠ 0) : ε j = 0 := by
      by_cases hjF : j ∈ F
      · exact le_antisymm (h.energy j hj).1 (hnonneg.trans (hmin j hjF))
      · exact (h.energy j hj).2 hjF
    have huniq (j : ℕ) (hj : X.occupation j ≠ 0) : j = i := by
      by_contra hji
      have hjSol := h.isOrbitalSolution hρ hj
      have hjAbs := hjSol.abs h.locallyIntegrable (fun a da ha hca => by
        have hh := h.lower a da (ha.memLp_top hca) hca (ha.hasH1Gradient hca)
        have hzF : ∀ k ∈ F, ε k = 0 := fun k hk => hz k (by rw [(h.filled k).1 hk]; norm_num)
        rw [hz j hj, zero_mul]
        refine le_trans (le_of_eq ?_) hh
        exact (Finset.sum_eq_zero fun k hk => by rw [hzF k hk, zero_mul]).symm)
      obtain ⟨b, _, hb⟩ := orbital_constant_sign hjSol hjAbs h.locallyIntegrable hvb
      have hjAbsNonzero : ¬ (fun x => ‖X.orbital j x‖) =ᵐ[volume] 0 := by
        intro hzero
        have hnorm := X.orthonormal j j hj hj
        simp only [ite_true] at hnorm
        have hp : (fun x => inner ℝ (X.orbital j x) (X.orbital j x)) =ᵐ[volume] fun _ => 0 :=
          hzero.mono fun x hx => by
            change ‖X.orbital j x‖ = 0 at hx
            simp [norm_eq_zero.mp hx]
        rw [integral_congr_ae hp, integral_zero] at hnorm
        exact zero_ne_one hnorm
      have hjPos (R : ℝ) : ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ b * X.orbital j x := by
        obtain ⟨m, hm, hball⟩ := hjAbs.exists_pos_le h.locallyIntegrable hvb
          (ae_of_all _ fun x => norm_nonneg _) hjAbsNonzero R
        exact ⟨m, hm, (hball.and hb).mono fun x hx hR => hx.2.symm ▸ hx.1 hR⟩
      have hprod : ∀ᵐ x, 0 < (c * X.orbital i x) * (b * X.orbital j x) :=
        (signed_pos_of_ball_lower hpos).mp ((signed_pos_of_ball_lower hjPos).mono
          fun x hjx hix => mul_pos hix hjx)
      have hI : Integrable (fun x => (c * X.orbital i x) * (b * X.orbital j x)) :=
        ((X.memLp i hi).const_mul c).integrable_mul ((X.memLp j hj).const_mul b)
      have hzI : ∫ x, (c * X.orbital i x) * (b * X.orbital j x) = 0 := by
        have ho := X.orthonormal i j hi hj
        simp only [ite_eq_right (Ne.symm hji), Real.inner_apply] at ho
        have heq (x : R3) : (c * X.orbital i x) * (b * X.orbital j x) =
            (c * b) * (X.orbital i x * X.orbital j x) := by ring
        calc
          _ = ∫ x, (c * b) * (X.orbital i x * X.orbital j x) :=
            integral_congr_ae (ae_of_all _ heq)
          _ = 0 := by rw [integral_const_mul, ho, mul_zero]
      have ha := (integral_eq_zero_iff_of_nonneg_ae (hprod.mono fun _ hx => hx.le) hI).mp hzI
      obtain ⟨x, hx, hx'⟩ := (hprod.and ha).exists
      exact hx.ne' hx'
    have hsingle (j : ℕ) : X.occupation j = if j = i then X.occupation i else 0 := by
      split_ifs with hji
      · subst j
        rfl
      · exact not_ne_iff.mp fun hj => hji (huniq j hj)
    have heq := X.trace.unique ((hasSum_ite_eq i (X.occupation i)).congr_fun hsingle)
    linarith [X.occupation_le_two i]
  have hiF : i ∈ F := by
    by_contra hn
    exact hε'.ne ((h.energy i hi).2 hn)
  have hfull := (h.filled i).1 hiF
  refine ⟨i, c, hfull, hε', fun j hj => ?_, hc, hsign, hpos⟩
  exact EquilateralTrimer.filled_index_unique X.toComplex hN' hj hfull

end SolvesLocalPotentialEquations

end MolecularGround.Fractional
