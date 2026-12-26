module
public import MolecularGround.Analysis.ContinuumMovingLensMass
open Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMovingPlateauCoverage (R S₀ w ε K e ρ : ℝ)
    (hR : 0 < R) (hS₀ : 2*R ≤ S₀) (hw : 0 < w) (hε : 0 < ε)
    (hK : 1 < K) (he : 0 < e) (hsmall : e*(S₀*K^2*(Real.exp w)^2) ≤ ε)
    (hρ : 2*K*R ≤ ρ) :
    ∃ S : ℝ, S₀ ≤ S ∧ e*(S*Real.exp w) ≤ ε ∧
      ((K*ρ ≤ S) ∨ (S*Real.exp w ≤ ρ/K)) := by
  let q := Real.exp w
  have hq : 1 ≤ q := Real.one_le_exp_iff.mpr hw.le
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hKp : 0 < K := zero_lt_one.trans hK
  have hS₀p : 0 < S₀ := (by positivity : 0 < 2*R).trans_le hS₀
  let S₁ := ε/(e*q)
  let S₂ := S₁/(K^2*q)
  have hS₁ : S₀*K^2*q ≤ S₁ := by
    apply (le_div_iff₀ (mul_pos he hqp)).2
    calc
      _ = e*(S₀*K^2*q^2) := by ring
      _ ≤ ε := hsmall
  have hS₂ : S₀ ≤ S₂ := by
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hKp) hqp)).2
    calc
      _ = S₀*K^2*q := by ring
      _ ≤ S₁ := hS₁
  have hS₀₁ : S₀ ≤ S₁ := by
    have hkq : 1 ≤ K^2*q := one_le_mul_of_one_le_of_one_le (by nlinarith only [hK,hKp,sq_nonneg (K-1)]) hq
    exact (show S₀ ≤ S₀*K^2*q from by rw [mul_assoc]; exact le_mul_of_one_le_right hS₀p.le hkq).trans hS₁
  have heq₁ : e*(S₁*q)=ε := by unfold S₁; field_simp
  have hS₂p : 0 < S₂ := hS₀p.trans_le hS₂
  have hS₂₁ : S₂ ≤ S₁ := by
    have hkq : 1 ≤ K^2*q := one_le_mul_of_one_le_of_one_le (by nlinarith only [hK,hKp,sq_nonneg (K-1)]) hq
    have hSp : 0 ≤ S₁ := hS₀p.le.trans hS₀₁
    exact div_le_self hSp hkq
  by_cases h : K*ρ ≤ S₁
  · exact ⟨S₁,hS₀₁,heq₁.le,Or.inl h⟩
  · refine ⟨S₂,hS₂,?_,Or.inr ?_⟩
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS₂₁ hqp.le) he.le).trans heq₁.le
    have hh : S₁ < K*ρ := lt_of_not_ge h
    have hE : S₂*q=S₁/K^2 := by unfold S₂; field_simp
    rw [hE]
    apply (div_le_iff₀ (sq_pos_of_pos hKp)).2
    calc
      S₁ ≤ K*ρ := hh.le
      _ = ρ/K*K^2 := by field_simp

theorem continuumTurningAngle_plateau (R η S w a lo hi : ℝ) (hR : 0 < R)
    (hθ : ContDiff ℝ ∞ (continuumTurningAngle R η S w a))
    (hCommon : ∀ r ≤ S,continuumTurningAngle R η S w a r=continuumFixedThresholdAngle R η r)
    (hTail : ∀ r ≥ S*Real.exp w,continuumTurningAngle R η S w a r=a)
    (hlo : 2*R ≤ lo) (hCoverage : hi ≤ S ∨ S*Real.exp w ≤ lo) :
    ∃ α : ℝ, (α=4*η ∨ α=a) ∧ ∀ r∈Ioo lo hi,
      continuumTurningAngle R η S w a r=α ∧ r*deriv (continuumTurningAngle R η S w a) r=0 := by
  let θ := continuumTurningAngle R η S w a
  rcases hCoverage with hIn|hOut
  · refine ⟨4*η,Or.inl rfl,fun r hr=>?_⟩
    have hEq (x : ℝ) (hx : x∈Ioo lo hi) : θ x=4*η := by
      unfold θ; rw [hCommon x (hx.2.le.trans hIn)]
      exact continuumFixedRamp_right (by linarith) (hlo.trans hx.1.le)
    have hLoc : θ =ᶠ[𝓝 r] fun _=>4*η := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hEq x hx
    exact ⟨hEq r hr,by rw [hLoc.deriv_eq,deriv_const,mul_zero]⟩
  · refine ⟨a,Or.inr rfl,fun r hr=>?_⟩
    have hEq (x : ℝ) (hx : x∈Ioo lo hi) : θ x=a := hTail x (hOut.trans hx.1.le)
    have hLoc : θ =ᶠ[𝓝 r] fun _=>a := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hEq x hx
    exact ⟨hEq r hr,by rw [hLoc.deriv_eq,deriv_const,mul_zero]⟩

theorem continuumLensInterval_exists (K ρ : ℝ) (hK : 1 < K) (hρ : 0 < ρ) :
    ∃ s l u t : ℝ, ρ/K < s ∧ t < K*ρ ∧ ρ/2 < s ∧ s < l ∧ l < ρ ∧ ρ < u ∧ u < t ∧ t < 2*ρ := by
  have hLo : max (ρ/K) (ρ/2) < ρ := max_lt (div_lt_self hρ hK) (by linarith)
  have hHi : ρ < min (K*ρ) (2*ρ) := lt_min (by nlinarith) (by linarith)
  let lo := max (ρ/K) (ρ/2)
  let hi := min (K*ρ) (2*ρ)
  let s := (2*lo+ρ)/3
  let l := (lo+2*ρ)/3
  let u := (hi+2*ρ)/3
  let t := (2*hi+ρ)/3
  have h₁ : lo < s := by unfold s lo; linarith
  have h₂ : t < hi := by unfold t hi; linarith
  refine ⟨s,l,u,t,(le_max_left _ _).trans_lt h₁,h₂.trans_le (min_le_left _ _),
    (le_max_right _ _).trans_lt h₁,?_,?_,?_,?_,h₂.trans_le (min_le_right _ _)⟩
  all_goals dsimp [s,l,u,t,lo,hi]; linarith

end MolecularGround
