module

public import MolecularGround.Proofs.FlatPatch
public import MolecularGround.Analysis.FasterDecaySums
public import MolecularGround.Analysis.ShellCutoff

/-!
# From every power of the distance to an exponential gain

Let `u` solve `(H - E) u = f` in a cone of directions, where `f` decays faster than `e^{-D|X|}`, and
let `u` be smaller than `e^{-D|X|}` times every power of `|X|`. Then `u` decays faster than
`e^{-D|X|}` (`exists_fasterDecay`).

The flat estimate over a cone bounds `u` in the shell `256 R ≤ |X| ≤ 512 R` by the terms of a
cutoff to `R ≤ |X| ≤ 2T`. All moments of `u` are finite, so the terms at `|X| ≥ T` vanish for large
`T`. The other terms have the factor `e^{-(3/4)σR}`, and the weight in the shell is at least
`e^{-(3/8)σR}` (`exists_shell_bound`). The sum over the shells gives the exponential gain.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {E D : ℝ} {u f : Config n → ℂ}

/-- A shell of a small cone. -/
def coneShell (e : Division n m q) (ν : Config m) (κ R : ℝ) : Set (Config n) :=
  {x | (256 * R ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ 512 * R) ∧
    (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
      ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2}

lemma isClosed_coneShell (e : Division n m q) (ν : Config m) (κ R : ℝ) :
    IsClosed (coneShell e ν κ R) :=
  ((isClosed_le continuous_const e.continuous_leaving.norm).inter
    (isClosed_le e.continuous_leaving.norm continuous_const)).inter
      ((isClosed_le (continuous_const.mul e.continuous_leaving.norm)
        (continuous_const.inner e.continuous_leaving)).inter
          (isClosed_le (e.continuous_staying.norm.pow 2)
            (continuous_const.mul (e.continuous_leaving.norm.pow 2))))

/-- The norm of the source of a cutoff. -/
lemma norm_cutoffSource_le {φ : Config n → ℝ} {C : ℝ} (hφ : IsBoundedCutoff C φ)
    (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) (x : Config n) :
    ‖cutoffSource φ w g x‖ ≤ C * (‖w x‖ + ∑ i, ‖g i x‖) := by
  have h1 : ‖∑ i, partialDeriv i φ x • g i x‖ ≤ C * ∑ i, ‖g i x‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hφ.deriv_le i x) (norm_nonneg _)
  have h2 : ‖(1 / 2 * Δ φ x) • w x‖ ≤ C * ‖w x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [hφ.laplacian_le x, abs_nonneg (Δ φ x)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

section Weights

variable (e : Division n m q) {ν : Config m} {s κ lam B σ R T : ℝ} {p : ℕ} {x : Config n}

/-- The weight for `|X| ≥ R`. -/
lemma flat_weight_le_pow' (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hB : B ≤ p) (hσ : 0 < σ) (hR : 1 ≤ R)
    (hr : R ≤ ‖e.leaving x‖) :
    ‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖) ≤
        ‖e.leaving x‖ ^ (p + 1) * Real.exp (D * ‖e.leaving x‖ + lam * ‖e.staying x‖) := by
  have hr0 : 0 < ‖e.leaving x‖ := by linarith
  refine (flat_weight_le_pow (D := D) (B := B) (σ := σ) (lam := lam) (y := ‖e.staying x‖)
    (s := (R / ‖e.leaving x‖) ^ (1 / 4 : ℝ) + capAngle ν κ (e.leaving x)) hB hR hr).trans ?_
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have h1 := (isFlatAngularWeight_capAngle hν hκ).nonneg (e.leaving x) (norm_pos_iff.1 hr0)
  have hR0 : 0 < R := by linarith
  have h2 : 0 ≤ σ * R * ((R / ‖e.leaving x‖) ^ (1 / 4 : ℝ) + capAngle ν κ (e.leaving x)) := by
    positivity
  linarith

/-- The weight at the source `f`. -/
lemma flat_weight_le_exp (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hB : B ≤ p) (hσ : 0 < σ) (hR : 1 ≤ R)
    (hs : 0 < s) (hls : lam ≤ s) (hσs : 3 / 2 * σ ≤ s) (hr : R ≤ ‖e.leaving x‖) :
    ‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖) ≤ Real.exp (-(3 / 4 * (σ * R))) *
        ((s / 2)⁻¹ ^ (p + 1) * (p + 1).factorial) *
          Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) := by
  refine (flat_weight_le_pow' e hν hκ hB hσ hR hr).trans ?_
  have hy := norm_nonneg (e.staying x)
  have h1 := pow_le_mul_exp (half_pos hs) (p + 1) (norm_nonneg (e.leaving x))
  have h2 : Real.exp (s / 2 * ‖e.leaving x‖) *
      Real.exp (D * ‖e.leaving x‖ + lam * ‖e.staying x‖) ≤ Real.exp (-(3 / 4 * (σ * R))) *
        Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : 3 / 4 * (σ * R) ≤ s / 2 * ‖e.leaving x‖ := by
      have := mul_le_mul hσs hr (by linarith) hs.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right hls hy
    linarith
  have h5 : 0 ≤ (s / 2)⁻¹ ^ (p + 1) * ((p + 1).factorial : ℝ) := by positivity
  have h6 := mul_le_mul_of_nonneg_right h1
    (Real.exp_pos (D * ‖e.leaving x‖ + lam * ‖e.staying x‖)).le
  have h7 := mul_le_mul_of_nonneg_left h2 h5
  linarith

/-- The weight where the cutoff varies. -/
lemma flat_weight_le_cutoff (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : B ≤ p) (hσ : 0 < σ)
    (hR : 2 < R) (hlam : 0 < lam) (hσl : 3 / 2 * σ ≤ lam * √κ) (hls : 2 * lam ≤ s)
    (hT : 1 ≤ Real.exp (-(3 / 4 * (σ * R))) * T) (hr : R ≤ ‖e.leaving x‖)
    (hx : ‖e.leaving x‖ ≤ 2 * R ∨ T ≤ ‖e.leaving x‖ ∨ x ∉ coneInterior e ν κ 1) :
    ‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖) ≤ Real.exp (-(3 / 4 * (σ * R))) *
        (‖e.leaving x‖ ^ (p + 2) * Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) := by
  have hy := norm_nonneg (e.staying x)
  have hr1 : 1 ≤ ‖e.leaving x‖ := by linarith
  have hε := Real.exp_pos (-(3 / 4 * (σ * R)))
  have h1 : Real.exp (D * ‖e.leaving x‖ + lam * ‖e.staying x‖) ≤
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (D * ‖e.leaving x‖ + 2 * lam * ‖e.staying x‖) ≤
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h3 : 0 ≤ ‖e.leaving x‖ ^ (p + 1) *
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖) := by positivity
  rw [pow_succ _ (p + 1), mul_right_comm]
  by_cases h4 : ‖e.leaving x‖ ≤ 2 * R ∨ x ∉ coneInterior e ν κ 1
  · refine (flat_weight_le e hν hκ hκ1 hB hσ hlam hσl hR hr h4).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg (e.leaving x)) (p + 1))
    have h6 := mul_le_mul_of_nonneg_right h5 hε.le
    have h7 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg h3 hε.le)
    linarith
  · have h5 : T ≤ ‖e.leaving x‖ := by tauto
    refine (flat_weight_le_pow' e hν hκ hB hσ (by linarith) hr).trans ?_
    have h6 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg (e.leaving x)) (p + 1))
    have h7 := mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left h5 hε.le)) h3
    linarith

end Weights

/-- The weighted source of a function under the cutoff to a shell. -/
def shellMajorant (e : Division n m q) (p : ℕ) (D s C₁ C₂ : ℝ) (w S : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) (x : Config n) : ℝ :=
  C₂ * ‖Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) • S x‖ +
    C₁ * (‖(‖e.leaving x‖ ^ (p + 2) *
        Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • w x‖ +
      ∑ i, ‖(‖e.leaving x‖ ^ (p + 2) *
        Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • g i x‖)

/-- **The source under the cutoff to a shell.** -/
lemma norm_shell_source_le (e : Division n m q) {ν : Config m} {s κ lam B σ R T C₁ : ℝ} {p : ℕ}
    {φ : Config n → ℝ} (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : B ≤ p) (hσ : 0 < σ)
    (hR : 2 < R) (hlam : 0 < lam) (hσl : 3 / 2 * σ ≤ lam * √κ) (hls : 2 * lam ≤ s)
    (hσs : 3 / 2 * σ ≤ s) (hT : 1 ≤ Real.exp (-(3 / 4 * (σ * R))) * T) (hC₁ : 0 ≤ C₁)
    (hφ : IsBoundedCutoff C₁ φ) (hφ0 : ∀ x, φ x ≠ 0 → R ≤ ‖e.leaving x‖)
    (hφ2 : ∀ x, (∃ i, partialDeriv i φ x ≠ 0) ∨ Δ φ x ≠ 0 → R ≤ ‖e.leaving x‖ ∧
      (‖e.leaving x‖ ≤ 2 * R ∨ T ≤ ‖e.leaving x‖ ∨ x ∉ coneInterior e ν κ 1))
    (w S : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) (x : Config n) :
    ‖(‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖)) • (φ x • S x + cutoffSource φ w g x)‖ ≤
        Real.exp (-(3 / 4 * (σ * R))) * shellMajorant e p D s C₁
          ((s / 2)⁻¹ ^ (p + 1) * (p + 1).factorial) w S g x := by
  have hs : 0 < s := by linarith
  have hε := Real.exp_pos (-(3 / 4 * (σ * R)))
  have hw0 : 0 ≤ ‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖) := by positivity
  have h1 : (‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖)) * ‖φ x • S x‖ ≤ Real.exp (-(3 / 4 * (σ * R))) *
        (((s / 2)⁻¹ ^ (p + 1) * (p + 1).factorial) *
          ‖Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) • S x‖) := by
    by_cases h3 : φ x = 0
    · rw [h3, zero_smul, norm_zero, mul_zero]
      positivity
    have h4 := flat_weight_le_exp (D := D) (lam := lam) e hν hκ hB hσ (by linarith) hs
      (by linarith) hσs (hφ0 x h3)
    have h5 : ‖φ x • S x‖ ≤ ‖S x‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x)
    refine (mul_le_mul h4 h5 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have h2 : (‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖)) * ‖cutoffSource φ w g x‖ ≤ Real.exp (-(3 / 4 * (σ * R))) *
        (C₁ * (‖(‖e.leaving x‖ ^ (p + 2) *
          Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • w x‖ +
            ∑ i, ‖(‖e.leaving x‖ ^ (p + 2) *
              Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • g i x‖)) := by
    by_cases h3 : (∃ i, partialDeriv i φ x ≠ 0) ∨ Δ φ x ≠ 0
    swap
    · push Not at h3
      rw [cutoffSource, h3.2]
      simp only [h3.1, zero_smul, Finset.sum_const_zero, neg_zero, mul_zero, sub_zero, norm_zero]
      positivity
    obtain ⟨h4, h5⟩ := hφ2 x h3
    have h6 := flat_weight_le_cutoff (D := D) e hν hκ hκ1 hB hσ hR hlam hσl hls hT h4 h5
    refine (mul_le_mul h6 (norm_cutoffSource_le hφ w g x) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    simp only [norm_smul, ← Finset.mul_sum]
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  rw [norm_smul, Real.norm_of_nonneg hw0, shellMajorant]
  have h3 := mul_le_mul_of_nonneg_left (norm_add_le (φ x • S x) (cutoffSource φ w g x)) hw0
  linarith

/-- **The state in a shell.** -/
theorem exists_shell_bound {e : Division n m q} {W l : Config n → ℂ}
    {g : Fin n × Fin 3 → Config n → ℂ} (hW : HasH2Laplacian W g l) {ν : Config m} (hν : ‖ν‖ = 1)
    {s κ lam a B C σ R₀ : ℝ} {p : ℕ} {K : Set (Config m)} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hB : 0 ≤ B) (hBp : B ≤ p) (hC : 0 ≤ C) (hσ : 0 < σ) (hlam : 0 < lam)
    (hσl : 3 / 2 * σ ≤ lam * √κ) (hls : 2 * lam ≤ s) (hσs : 3 / 2 * σ ≤ s)
    (hK : ∀ x ∈ coneRegion e ν κ 1, e.leaving x ∈ coneOver K ∧ ‖e.staying x‖ ≤ a * ‖e.leaving x‖)
    (hWm : MemLp (fun x => (‖e.leaving x‖ ^ (p + 2) *
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • W x) 2
        (volume.restrict (coneRegion e ν κ 1)))
    (hgm : ∀ i, MemLp (fun x => (‖e.leaving x‖ ^ (p + 2) *
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • g i x) 2
        (volume.restrict (coneRegion e ν κ 1)))
    (hSm : MemLp (fun x => Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) •
      mol.shifted E W l x) 2 (volume.restrict (coneRegion e ν κ 1)))
    (hest : ∀ R ≥ R₀, ∀ (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian v dv lv → HasCompactSupport v → (∀ x, v x ≠ 0 → e.leaving x ∈ coneOver K ∧
        R ≤ ‖e.leaving x‖ ∧ ‖e.staying x‖ ≤ a * ‖e.leaving x‖) →
      ∫ x, ‖Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x) • v x‖ ^ 2 ≤
        C * ∫ x, ‖(‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
          lam * ‖e.staying x‖)) • mol.shifted E v lv x‖ ^ 2) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ R ≥ R₀, 3 ≤ R →
      ∫ x in coneShell e ν κ R, ‖Real.exp (D * ‖e.leaving x‖) • W x‖ ^ 2 ≤
        Λ * Real.exp (-(3 / 4 * (σ * R))) := by
  obtain ⟨C₁, hC₁, hcut⟩ := exists_shell_cutoff e ν hκ
  have hs : 0 < s := by linarith
  set Ω := coneRegion e ν κ 1 with hΩ
  have mΩ : MeasurableSet Ω := (isClosed_coneRegion e ν κ 1).measurableSet
  set J := shellMajorant e p D s C₁ ((s / 2)⁻¹ ^ (p + 1) * (p + 1).factorial) W
    (mol.shifted E W l) g with hJ
  have hJm : MemLp J 2 (volume.restrict Ω) := (hSm.norm.const_mul _).add
    ((hWm.norm.add (memLp_finsetSum _ fun i _ => (hgm i).norm)).const_mul C₁)
  refine ⟨C * ∫ x in Ω, J x ^ 2, mul_nonneg hC (integral_nonneg fun x => sq_nonneg _),
    fun R hR hR3 => ?_⟩
  have hR0 : 0 < R := by linarith
  set ε := Real.exp (-(3 / 4 * (σ * R))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set T := max (512 * R) (Real.exp (3 / 4 * (σ * R))) with hT
  have hT1 : 512 * R ≤ T := le_max_left _ _
  have hTε : 1 ≤ ε * T := by
    have h1 : 1 = ε * Real.exp (3 / 4 * (σ * R)) := by
      rw [hε, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact h1.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε0.le)
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2⟩ := hcut R (by linarith) T (by linarith)
  have hη := isFlatAngularWeight_capAngle hν hκ
  -- The function under the cutoff.
  have hv := HasH2Laplacian.smul_of_bounded hW hφ.smooth (C := 1 + C₁)
    (fun x => (hφ.le_one x).trans (by linarith)) (fun i x => (hφ.deriv_le i x).trans (by linarith))
    fun x => (hφ.laplacian_le x).trans (by linarith)
  set v : Config n → ℂ := fun x => φ x • W x with hvdef
  set lv : Config n → ℂ := fun x => φ x • l x + (2 : ℝ) • ∑ i, partialDeriv i φ x • g i x +
    Δ φ x • W x with hlv
  have hvs : ∀ x, mol.shifted E v lv x = φ x • mol.shifted E W l x + cutoffSource φ W g x :=
    fun x => by
      rw [Molecule.shifted, Molecule.shifted, cutoffSource]
      module
  have hvφ : ∀ x, v x ≠ 0 → φ x ≠ 0 := fun x hx h => hx (by simp only [hvdef, h, zero_smul])
  have hvc : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Config n) (2 * T + |a| * (2 * T))) fun x hx => ?_
    have h1 := hφ0 x (hvφ x hx)
    have h2 := (hK x h1.1).2
    have h3 : ‖x‖ ≤ ‖e.leaving x‖ + ‖e.staying x‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [e.norm_sq_eq]
      nlinarith [norm_nonneg (e.leaving x), norm_nonneg (e.staying x)]
    have h4 : a * ‖e.leaving x‖ ≤ |a| * (2 * T) :=
      mul_le_mul (le_abs_self a) h1.2.2 (norm_nonneg _) (abs_nonneg a)
    rw [mem_closedBall_zero_iff]
    linarith [h1.2.2]
  have h1 := hest R hR v lv _ hv hvc fun x hx => by
    have h1 := hφ0 x (hvφ x hx)
    exact ⟨(hK x h1.1).1, h1.2.1, (hK x h1.1).2⟩
  set G : Config n → ℝ := e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) with hG
  -- The right side.
  have h2 : ∀ x, ‖(‖e.leaving x‖ * Real.exp (G x + lam * ‖e.staying x‖)) •
      mol.shifted E v lv x‖ ≤ Ω.indicator (fun x => ε * J x) x := fun x => by
    by_cases hx : x ∈ Ω
    swap
    · have k1 : φ x = 0 := by_contra fun h => hx (hφ0 x h).1
      have k2 : (∀ i, partialDeriv i φ x = 0) ∧ Δ φ x = 0 := by
        constructor
        · exact fun i => by_contra fun h => hx (hφ2 x (Or.inl ⟨i, h⟩)).1
        · exact by_contra fun h => hx (hφ2 x (Or.inr h)).1
      rw [Set.indicator_of_notMem hx, hvs, k1, cutoffSource, k2.2]
      simp [k2.1]
    rw [Set.indicator_of_mem hx, hvs]
    exact norm_shell_source_le e hν hκ hκ1 hBp hσ (by linarith) hlam hσl hls hσs hTε hC₁ hφ
      (fun x hx => (hφ0 x hx).2.1) (fun x hx => (hφ2 x hx).2) W (mol.shifted E W l) g x
  have h3 : ∫ x, ‖(‖e.leaving x‖ * Real.exp (G x + lam * ‖e.staying x‖)) •
      mol.shifted E v lv x‖ ^ 2 ≤ ε ^ 2 * ∫ x in Ω, J x ^ 2 := by
    rw [← integral_const_mul, ← integral_indicator mΩ]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_ (ae_of_all _ fun x => ?_)
    · rw [integrable_indicator_iff mΩ]
      have := hJm.integrable_norm_pow two_ne_zero
      simp only [Real.norm_eq_abs, sq_abs] at this
      exact this.const_mul _
    · refine (pow_le_pow_left₀ (norm_nonneg _) (h2 x) 2).trans (le_of_eq ?_)
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_pow]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_pow two_ne_zero]
  -- The left side.
  have hcont := e.continuousOn_flatExponent hη D B σ hR0 (v := v) fun x hx =>
    (hφ0 x (hvφ x hx)).2.1
  have h4 : MemLp (fun x => Real.exp (G x) • v x) 2 volume :=
    memLp_smul_of_isCompact hvc.isCompact hcont.1.rexp hv.hasH1Gradient.memLp
      (ae_of_all _ fun x => image_eq_zero_of_notMem_tsupport)
  have h5 : ∫ x in coneShell e ν κ R, ‖Real.exp (D * ‖e.leaving x‖) • W x‖ ^ 2 ≤
      ε⁻¹ * ∫ x, ‖Real.exp (G x) • v x‖ ^ 2 := by
    have i1 := h4.integrable_norm_pow two_ne_zero
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral
      (s := coneShell e ν κ R) i1 (ae_of_all _ fun x => sq_nonneg _)) (inv_pos.2 hε0).le)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (i1.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem (isClosed_coneShell e ν κ R).measurableSet] with x hx
    obtain ⟨k1, k2⟩ := mem_coneInterior_of_angle e hκ hκ1 (by linarith [hx.1.1]) hx.2.1 hx.2.2
    have k3 : φ x = 1 := hφ1 x k1 (by linarith [hx.1.1]) (hx.1.2.trans hT1)
    have k4 := le_flat_weight (D := D) hB hσ hR0 hx.1.1 k2
    change _ ≤ Real.exp (G x) at k4
    simp only [hvdef, k3, one_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_inv_mul_iff₀ hε0]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) k4 2)
    rw [mul_pow, ← Real.exp_nat_mul (-(3 / 8 * (σ * R))), mul_comm, hε]
    congr 2
    push_cast
    ring
  calc _ ≤ ε⁻¹ * (C * (ε ^ 2 * ∫ x in Ω, J x ^ 2)) :=
        h5.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hC))
          (inv_pos.2 hε0).le)
    _ = _ := by
        field_simp

lemma memLp_restrict_mono {g : Config n → ℂ} {S T : Set (Config n)} (hST : S ⊆ T)
    (h : MemLp g 2 (volume.restrict T)) : MemLp g 2 (volume.restrict S) :=
  h.mono_measure (Measure.restrict_mono hST le_rfl)

lemma memLp_union {g : Config n → ℂ} (hg : AEStronglyMeasurable g volume) {S T : Set (Config n)}
    (h1 : MemLp g 2 (volume.restrict S)) (h2 : MemLp g 2 (volume.restrict T)) :
    MemLp g 2 (volume.restrict (S ∪ T)) :=
  (eLpNorm_restrict_union_le hg S T).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

/-- **The sum over the shells.** -/
theorem memLp_of_shell_bound {e : Division n m q} {W : Config n → ℂ} (hW : MemLp W 2 volume)
    {ν : Config m} {κ σ Λ R₁ : ℝ} (hκ1 : κ ≤ 1) (hD : 0 ≤ D) (hσ : 0 < σ) (hR₁ : 1 ≤ R₁)
    (hΛ : 0 ≤ Λ) (h : ∀ R ≥ R₁, ∫ x in coneShell e ν κ R, ‖Real.exp (D * ‖e.leaving x‖) • W x‖ ^ 2 ≤
      Λ * Real.exp (-(3 / 4 * (σ * R)))) :
    MemLp (fun x => Real.exp ((D + σ / 8192) * ‖e.leaving x‖ + σ / 8192 * ‖e.staying x‖) • W x) 2
      (volume.restrict {x | 256 * R₁ ≤ ‖e.leaving x‖ ∧
        (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
          ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2}) := by
  have mW := hW.aestronglyMeasurable
  have hexp : ∀ t s : ℝ, Measurable fun x : Config n =>
      Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) := fun t s => by
    simpa using measurable_powWeight e 0 t s
  refine memLp_of_shells ((hexp _ _).aestronglyMeasurable.smul mW)
    (T := fun k : ℕ => coneShell e ν κ (R₁ + k)) (fun x hx => Set.mem_iUnion.2 ?_)
    (C := √Λ) (b := σ / 4) (by positivity) fun k => ?_
  · have h1 : 0 ≤ ‖e.leaving x‖ / 256 - R₁ := by linarith [hx.1]
    have h2 := Nat.floor_le h1
    have h3 := Nat.lt_floor_add_one (‖e.leaving x‖ / 256 - R₁)
    exact ⟨⌊‖e.leaving x‖ / 256 - R₁⌋₊, ⟨by linarith, by linarith⟩, hx.2⟩
  · set R : ℝ := R₁ + k with hR
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hR1 : R₁ ≤ R := by linarith
    set S := coneShell e ν κ R with hS
    have mS : MeasurableSet S := (isClosed_coneShell e ν κ R).measurableSet
    set G : Config n → ℂ := fun x => Real.exp (D * ‖e.leaving x‖) • W x with hG
    have hGm : MemLp G 2 (volume.restrict S) := by
      refine (hW.restrict S).of_le_mul (c := Real.exp (D * (512 * R)))
        ((Real.continuous_exp.comp (continuous_const.mul
          e.continuous_leaving.norm)).aestronglyMeasurable.smul mW).restrict ?_
      filter_upwards [ae_restrict_mem mS] with x hx
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.1.2 hD))
        (norm_nonneg _)
    have h1 : eLpNorm G 2 (volume.restrict S) ≤
        ENNReal.ofReal √(Λ * Real.exp (-(3 / 4 * (σ * R)))) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict mS.nullMeasurableSet]
      refine eLpNorm_le_ofReal_sqrt
        ((memLp_indicator_iff_restrict mS.nullMeasurableSet).2 hGm) ?_
      refine le_trans (le_of_eq ?_) (h R hR1)
      rw [← integral_indicator mS]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, hG]
      · simp only [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    have h2 : eLpNorm (fun x => Real.exp ((D + σ / 8192) * ‖e.leaving x‖ +
        σ / 8192 * ‖e.staying x‖) • W x) 2 (volume.restrict S) ≤
          ENNReal.ofReal (Real.exp (σ / 8 * R)) * eLpNorm G 2 (volume.restrict S) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hexp _ _).aestronglyMeasurable.smul mW).restrict ?_ 2
      filter_upwards [ae_restrict_mem mS] with x hx
      have hr0 := norm_nonneg (e.leaving x)
      have hy0 := norm_nonneg (e.staying x)
      have h3 : ‖e.staying x‖ ≤ ‖e.leaving x‖ := by
        refine le_of_sq_le_sq (hx.2.2.trans ?_) hr0
        nlinarith [sq_nonneg ‖e.leaving x‖]
      change ‖Real.exp ((D + σ / 8192) * ‖e.leaving x‖ + σ / 8192 * ‖e.staying x‖) • W x‖ ≤
        Real.exp (σ / 8 * R) * ‖Real.exp (D * ‖e.leaving x‖) • W x‖
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left (add_le_add hx.1.2 (h3.trans hx.1.2))
        (by positivity : 0 ≤ σ / 8192)
      linarith
    refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.sqrt_mul hΛ]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : √(Real.exp (-(3 / 4 * (σ * R)))) = Real.exp (-(3 / 8 * (σ * R))) := by
      rw [← Real.exp_half]
      congr 1
      ring
    rw [h5, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
    have h6 : σ * k ≤ σ * R := mul_le_mul_of_nonneg_left (by linarith) hσ.le
    linarith

/-- The other electrons are not far in a small cone. -/
lemma leaving_of_mem_coneRegion (e : Division n m q) {ν : Config m} (hν : ‖ν‖ = 1) {κ a : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) (ha : 0 < a) (hκa : 8 * κ ≤ a ^ 2) {x : Config n}
    (hx : x ∈ coneRegion e ν κ 1) : 1 / 2 ≤ ‖e.leaving x‖ ∧
      (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧ ‖e.staying x‖ ≤ a * ‖e.leaving x‖ := by
  have h1 := coneRegion_subset_leavingRegion e hν hκ1 zero_le_one hx
  refine ⟨h1.1, h1.2, le_of_sq_le_sq ?_ (by positivity)⟩
  have h2 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
    simpa [hν] using real_inner_le_norm ν (e.leaving x)
  have h3 : (1 - κ) * ‖x‖ ≤ ‖e.leaving x‖ := hx.2.trans h2
  have h4 := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg x)) h3 2
  have h5 : ‖x‖ ^ 2 ≤ (1 + 8 * κ) * ((1 - κ) * ‖x‖) ^ 2 := by
    have h6 : 1 ≤ (1 + 8 * κ) * (1 - κ) ^ 2 := by nlinarith [mul_pos hκ hκ, pow_pos hκ 3]
    nlinarith [sq_nonneg ‖x‖]
  have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + 8 * κ)
  have h8 := mul_le_mul_of_nonneg_right hκa (sq_nonneg ‖e.leaving x‖)
  rw [e.norm_sq_eq] at h5
  nlinarith

/-- The gain in three regions: small distances, shells, and other electrons that are far. -/
lemma exists_gain_of_regions {e : Division n m q} (mu : AEStronglyMeasurable u volume)
    {ν : Config m} {κ κ₀ s b c₂ M : ℝ} (hκ : 0 < κ) (hκκ : κ ≤ κ₀) (hs0 : 0 < s) (hb : 0 < b)
    (hc₂ : 0 < c₂) (hM : 1 ≤ M)
    (h1 : MemLp (fun x => Real.exp ((D - 1) * ‖e.leaving x‖ + b * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | e.leaving x ∈ coneOver (unitCap ν κ₀)}))
    (h2 : MemLp (fun x => Real.exp ((D + c₂) * ‖e.leaving x‖ + c₂ * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | M ≤ ‖e.leaving x‖ ∧ (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
        ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2}))
    (h3 : MemLp (fun x => Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖) • u x) 2
      (volume.restrict (leavingRegion e ν κ₀ (1 / 16)))) :
    ∃ c > 0, MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
        (volume.restrict {x | e.leaving x ≠ 0 ∧
          (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ}) := by
  have hexp : ∀ t s : ℝ, Measurable fun x : Config n =>
      Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) := fun t s => by
    simpa using measurable_powWeight e 0 t s
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  set c := min b (min c₂ (s / (1 + 2 / √κ))) with hc
  have hc0 : 0 < c := by positivity
  have hcb : c ≤ b := min_le_left _ _
  have hcσ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcs : c * (1 + 2 / √κ) ≤ s :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hcone : ∀ x : Config n, (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ →
      (1 - κ₀) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := fun x hx =>
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hx
  have hcl := e.continuous_leaving
  have o1 : IsClosed {x : Config n | (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ} :=
    isClosed_le (continuous_const.mul hcl.norm) (continuous_const.inner hcl)
  have o2 : IsClosed {x : Config n | M ≤ ‖e.leaving x‖} := isClosed_le continuous_const hcl.norm
  have o3 : MeasurableSet {x : Config n | e.leaving x ≠ 0} :=
    (isOpen_ne.preimage hcl).measurableSet
  refine ⟨c, hc0, ?_⟩
  -- Small distances.
  have k1 : MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | (e.leaving x ≠ 0 ∧
        (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ) ∧ ‖e.leaving x‖ ≤ M}) := by
    have hsub : {x : Config n | (e.leaving x ≠ 0 ∧ (1 - κ / 32) * ‖e.leaving x‖ ≤
        ⟪ν, e.leaving x⟫_ℝ) ∧ ‖e.leaving x‖ ≤ M} ⊆
          {x | e.leaving x ∈ coneOver (unitCap ν κ₀)} := fun x hx =>
      mem_coneOver_unitCap hx.1.1 (hcone x hx.1.2)
    refine memLp_smul_of_weight_le ((o3.inter o1.measurableSet).inter
      (isClosed_le hcl.norm continuous_const).measurableSet) (memLp_restrict_mono hsub h1) mu
        (hexp _ _) (C := Real.exp ((1 + c) * M)) fun x hx => ?_
    rw [abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ 1 + c)
    have h5 := mul_le_mul_of_nonneg_right hcb (norm_nonneg (e.staying x))
    linarith
  -- The shells.
  have k2 : MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | M ≤ ‖e.leaving x‖ ∧ (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
        ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2}) := by
    refine memLp_smul_of_weight_le ((o2.inter (o1.inter (isClosed_le
      (e.continuous_staying.norm.pow 2) (continuous_const.mul (hcl.norm.pow 2))))).measurableSet)
        h2 mu (hexp _ _) (C := 1) fun x hx => ?_
    rw [abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le, one_mul]
    gcongr
  -- The other electrons are far.
  have k3 : MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | M ≤ ‖e.leaving x‖ ∧ (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
        κ / 4 * ‖e.leaving x‖ ^ 2 ≤ ‖e.staying x‖ ^ 2}) := by
    have hsub : {x : Config n | M ≤ ‖e.leaving x‖ ∧ (1 - κ / 32) * ‖e.leaving x‖ ≤
        ⟪ν, e.leaving x⟫_ℝ ∧ κ / 4 * ‖e.leaving x‖ ^ 2 ≤ ‖e.staying x‖ ^ 2} ⊆
          leavingRegion e ν κ₀ (1 / 16) := fun x hx =>
      ⟨le_trans (by linarith) hx.1, hcone x hx.2.1⟩
    refine memLp_smul_of_weight_le ((o2.inter (o1.inter (isClosed_le (continuous_const.mul
      (hcl.norm.pow 2)) (e.continuous_staying.norm.pow 2)))).measurableSet)
        (memLp_restrict_mono hsub h3) mu (hexp _ _) (C := 1) fun x hx => ?_
    rw [abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le, one_mul]
    refine Real.exp_le_exp.2 ?_
    have h3 : √κ / 2 * ‖e.leaving x‖ ≤ ‖e.staying x‖ := by
      refine le_of_sq_le_sq (le_trans (le_of_eq ?_) hx.2.2) (norm_nonneg _)
      rw [mul_pow, div_pow, Real.sq_sqrt hκ.le]
      norm_num
    have h4 : ‖e.leaving x‖ ≤ 2 / √κ * ‖e.staying x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsκ]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hc0.le
    have h6 := mul_le_mul_of_nonneg_right hcs (norm_nonneg (e.staying x))
    linarith
  have mF : AEStronglyMeasurable (fun x =>
      Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) volume :=
    (hexp _ _).aestronglyMeasurable.smul mu
  refine memLp_restrict_mono (fun x hx => ?_) (memLp_union mF k1 (memLp_union mF k2 k3))
  rcases le_total ‖e.leaving x‖ M with h3 | h3
  · exact Or.inl ⟨hx, h3⟩
  · rcases le_total (‖e.staying x‖ ^ 2) (κ / 4 * ‖e.leaving x‖ ^ 2) with h4 | h4
    · exact Or.inr (Or.inl ⟨h3, hx.2, h4⟩)
    · exact Or.inr (Or.inr ⟨h3, hx.2, h4⟩)

/-- **The gain near a direction.** -/
theorem exists_local_fasterDecay (hS : StayingEstimate) (hV : SlowVariation)
    (hLC : LocalCompactness) {e : Division n m q} {𝒰 : Set (Config m)} (hm : 1 ≤ m) (hD : 0 < D)
    (h𝒰 : IsDirectionCone 𝒰) {ι : Type*} [Fintype ι] {φ : ι → Config q → ℝ}
    (hφ : IsSolutionBasis mol (E + 1 / 2 * D ^ 2) φ) (hs : SolvesWithSource mol E u f)
    (h1 : ∀ K ⊆ 𝒰, IsCompact K → ∀ B, ∃ C, HasPolynomialBound e D K u 0 B C)
    (h2 : ∀ K ⊆ 𝒰, IsCompact K → ∃ w > 0, ∃ B C, HasPolynomialBound e D K u w B C)
    (hw : HasStayingWeight e D 𝒰 u) (hf : HasFasterDecay e D 𝒰 f) {ν : Config m} (hν : ‖ν‖ = 1)
    (hν𝒰 : ν ∈ 𝒰) : ∃ κ > 0, ∃ c > 0,
      MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
        (volume.restrict {x | e.leaving x ≠ 0 ∧
          (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ}) := by
  obtain ⟨gu, hgu⟩ := hs.memH1
  have mu := hgu.memLp.aestronglyMeasurable
  obtain ⟨κ₀, hκ₀, hκ₀', hcone, hcap, -⟩ := h𝒰.exists_near hν hν𝒰
  obtain ⟨W, l, g, hW, hWu, s, hs0, hum, hfm, hgm⟩ :=
    exists_localized_moments (e := e) hs hD.le hν hκ₀ hκ₀' hcone hcap h1 h2 hf
  obtain ⟨a, ha, hest⟩ := exists_flat_cone_estimate hS hV hLC mol e E hm hD h𝒰
    (isCompact_unitCap ν κ₀) hcap (half_pos hs0) hφ
  -- The small cone.
  obtain ⟨κ, hκ, hκa, hκb⟩ : ∃ κ > 0, κ ≤ κ₀ / 16 ∧ 8 * κ ≤ a ^ 2 :=
    ⟨min (κ₀ / 16) (a ^ 2 / 8), by positivity, min_le_left _ _, by
      linarith [min_le_right (κ₀ / 16) (a ^ 2 / 8)]⟩
  have hκ1 : κ ≤ 1 / 32 := by linarith
  obtain ⟨B, hB, C, hC, σ₀, hσ₀, hest⟩ := hest (capAngle ν κ) (isFlatAngularWeight_capAngle hν hκ)
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hΩ₀ : coneRegion e ν κ 1 ⊆ coneRegion e ν (κ₀ / 16) 1 := fun x hx =>
    ⟨hx.1, (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)).trans hx.2⟩
  have hsκ1 : √κ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ : ∃ σ > 0, σ ≤ σ₀ ∧ 3 / 2 * σ ≤ s / 2 * √κ :=
    ⟨min σ₀ (s / 3 * √κ), by positivity, min_le_left _ _, by
      linarith [min_le_right σ₀ (s / 3 * √κ)]⟩
  obtain ⟨R₀, hR₀, hest⟩ := hest σ ⟨hσ, hσ₁⟩
  obtain ⟨p, hp⟩ := exists_nat_ge B
  set Ω := coneRegion e ν κ 1 with hΩ
  have mΩ : MeasurableSet Ω := (isClosed_coneRegion e ν κ 1).measurableSet
  have hgeo := fun x (hx : x ∈ Ω) => leaving_of_mem_coneRegion e hν hκ (by linarith) ha hκb hx
  have hΩZ : Ω ⊆ leavingRegion e ν κ₀ (1 / 16) := fun x hx =>
    ⟨by linarith [(hgeo x hx).1], by nlinarith [hgeo x hx]⟩
  have hΩW : ∀ x ∈ Ω, W x = u x ∧ mol.shifted E W l x = f x := fun x hx =>
    hWu x (by linarith [(hgeo x hx).1]) (by nlinarith [hgeo x hx])
  -- The shells.
  obtain ⟨Λ, hΛ, hsh⟩ := exists_shell_bound (e := e) (E := E) (mol := mol) (D := D) (s := s)
    (lam := s / 2) (a := a) (p := p) (K := unitCap ν κ₀) hW hν hκ (by linarith) hB.le hp hC hσ
    (half_pos hs0) hσ₂ (by linarith) (by nlinarith) (fun x hx => ⟨mem_coneOver_unitCap
      (norm_pos_iff.1 (by linarith [(hgeo x hx).1])) (hΩZ hx).2, (hgeo x hx).2.2⟩)
    ((memLp_restrict_mono hΩZ (hum (p + 2))).ae_eq (by
      filter_upwards [ae_restrict_mem mΩ] with x hx
      rw [(hΩW x hx).1]))
    (fun i => memLp_restrict_mono hΩ₀ (hgm (p + 2) i))
    ((memLp_restrict_mono hΩZ hfm).ae_eq (by
      filter_upwards [ae_restrict_mem mΩ] with x hx
      rw [(hΩW x hx).2])) hest
  have hR₁ : 1 ≤ max R₀ 3 := le_max_of_le_left hR₀
  set R₁ := max R₀ 3 with hR₁'
  have hS₂ := memLp_of_shell_bound (e := e) hW.hasH1Gradient.memLp (ν := ν) (κ := κ)
    (by linarith) hD.le hσ hR₁ hΛ fun R hR =>
      hsh R ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hR)
  obtain ⟨b, hb, hwb⟩ := hw _ hcap (isCompact_unitCap ν κ₀)
  have hcl := e.continuous_leaving
  have mS : MeasurableSet {x : Config n | 256 * R₁ ≤ ‖e.leaving x‖ ∧
      (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
        ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2} :=
    ((isClosed_le continuous_const hcl.norm).inter ((isClosed_le (continuous_const.mul hcl.norm)
      (continuous_const.inner hcl)).inter (isClosed_le (e.continuous_staying.norm.pow 2)
        (continuous_const.mul (hcl.norm.pow 2))))).measurableSet
  refine ⟨κ / 32, by positivity, exists_gain_of_regions mu hκ (by linarith) hs0 hb
    (by positivity : 0 < σ / 8192) (by linarith : 1 ≤ 256 * R₁) (hwb 1 one_pos) (hS₂.ae_eq ?_)
      (by simpa only [pow_zero, one_mul] using hum 0)⟩
  filter_upwards [ae_restrict_mem mS] with x hx
  have h3 : 256 * R₁ ≤ ‖e.leaving x‖ := hx.1
  rw [(hWu x (by linarith) (by nlinarith [hx.2.1])).1]

/-- **The exponential gain.** Let `u` solve `(H - E) u = f`, where `f` decays faster than
`e^{-D|X|}` in the directions of `𝒰`. If `u` is smaller than `e^{-D|X|}` times every power of `|X|`,
then it decays faster than `e^{-D|X|}`. -/
theorem exists_fasterDecay (hS : StayingEstimate) (hV : SlowVariation)
    (hLC : LocalCompactness) {e : Division n m q} {𝒰 : Set (Config m)} (hm : 1 ≤ m) (hD : 0 < D)
    (h𝒰 : IsDirectionCone 𝒰) {ι : Type*} [Fintype ι] {φ : ι → Config q → ℝ}
    (hφ : IsSolutionBasis mol (E + 1 / 2 * D ^ 2) φ) (hs : SolvesWithSource mol E u f)
    (h1 : ∀ K ⊆ 𝒰, IsCompact K → ∀ B, ∃ C, HasPolynomialBound e D K u 0 B C)
    (h2 : ∀ K ⊆ 𝒰, IsCompact K → ∃ w > 0, ∃ B C, HasPolynomialBound e D K u w B C)
    (hw : HasStayingWeight e D 𝒰 u) (hf : HasFasterDecay e D 𝒰 f) : HasFasterDecay e D 𝒰 u := by
  obtain ⟨gu, hgu⟩ := hs.memH1
  have mu := hgu.memLp.aestronglyMeasurable
  intro K hK𝒰 hK
  refine hK.induction_on (p := fun K => ∃ c > 0,
    MemLp (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
      (volume.restrict {x | e.leaving x ∈ coneOver K})) ?_ ?_ ?_ fun X hX => ?_
  · refine ⟨1, one_pos, ?_⟩
    have h3 : {x : Config n | e.leaving x ∈ coneOver (∅ : Set (Config m))} = ∅ := by
      ext x
      simp [coneOver]
    rw [h3, Measure.restrict_empty]
    simp [MemLp]
  · rintro S T hST ⟨c, hc, h3⟩
    refine ⟨c, hc, memLp_restrict_mono ?_ h3⟩
    rintro x ⟨t, ht, Y, hY, h4⟩
    exact ⟨t, ht, Y, hST hY, h4⟩
  · rintro S T ⟨c, hc, h3⟩ ⟨c', hc', h4⟩
    refine ⟨min c c', lt_min hc hc', ?_⟩
    have mw : Measurable fun x : Config n =>
        Real.exp ((D + min c c') * ‖e.leaving x‖ + min c c' * ‖e.staying x‖) := by
      simpa using measurable_powWeight e 0 (D + min c c') (min c c')
    refine memLp_restrict_mono ?_ (memLp_union (mw.aestronglyMeasurable.smul mu)
      (memLp_gain_mono (min_le_left _ _) h3) (memLp_gain_mono (min_le_right _ _) h4))
    rintro x ⟨t, ht, Y, hY | hY, h5⟩
    · exact Or.inl ⟨t, ht, Y, hY, h5⟩
    · exact Or.inr ⟨t, ht, Y, hY, h5⟩
  · have hX0 : X ≠ 0 := (h𝒰.isOpenCone hm).ne_zero X (hK𝒰 hX)
    have hr : 0 < ‖X‖ := norm_pos_iff.2 hX0
    have hν : ‖‖X‖⁻¹ • X‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    obtain ⟨κ, hκ, c, hc, h3⟩ := exists_local_fasterDecay hS hV hLC hm hD h𝒰 hφ hs h1 h2 hw hf hν
      (h𝒰.smul_mem _ (inv_pos.2 hr) X (hK𝒰 hX))
    set U : Set (Config m) := {Y | Y ≠ 0 ∧ (1 - κ) * ‖Y‖ < ⟪‖X‖⁻¹ • X, Y⟫_ℝ} with hU
    have oU : IsOpen U := isOpen_ne.inter
      (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))
    have hXU : X ∈ U := by
      refine ⟨hX0, ?_⟩
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h4 : ‖X‖⁻¹ * ‖X‖ ^ 2 = ‖X‖ := by field_simp
      rw [h4]
      nlinarith
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (oU.mem_nhds hXU), c, hc, memLp_restrict_mono ?_ h3⟩
    rintro x ⟨t, ht, Y, hY, h4⟩
    have h5 : (1 - κ) * ‖Y‖ < ⟪‖X‖⁻¹ • X, Y⟫_ℝ := hY.2
    refine ⟨by rw [h4]; exact smul_ne_zero ht.ne' hY.1, ?_⟩
    rw [h4, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h5.le ht.le

end MolecularGround
