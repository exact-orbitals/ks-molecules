module
public import MolecularGround.Analysis.ContinuumThresholdGrid
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumThresholdGridAngle_cover (η δ α : ℝ)
    (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hlo : -Real.pi-δ≤α) (hhi : α≤Real.pi-12*η) :
    ∃ j : Fin 4,4*η≤2*continuumThresholdGridAngle η δ j+α ∧
      2*continuumThresholdGridAngle η δ j+α≤Real.pi-4*η := by
  have hLast : 4*η≤2*continuumThresholdGridAngle η δ 3+α := by
    rw [continuumThresholdGridAngle_last]
    linarith
  have hu₀ : 2*continuumThresholdGridAngle η δ 0+α≤Real.pi-4*η := by rw [continuumThresholdGridAngle_zero];linarith
  have hStep (n : ℕ) : continuumThresholdGridAngle η δ (n+1)-continuumThresholdGridAngle η δ n=(Real.pi/2+δ-4*η)/3 := by
    unfold continuumThresholdGridAngle
    push_cast
    ring
  have hGap (n : ℕ) : 2*(continuumThresholdGridAngle η δ (n+1)-continuumThresholdGridAngle η δ n)≤Real.pi-8*η := by
    rw [hStep]
    linarith [Real.pi_pos]
  by_cases j0 : 4*η≤2*continuumThresholdGridAngle η δ 0+α
  · exact ⟨0,j0,hu₀⟩
  by_cases j1 : 4*η≤2*continuumThresholdGridAngle η δ 1+α
  · exact ⟨1,j1,by have h := hGap 0;norm_num at h;change 2*continuumThresholdGridAngle η δ 1+α≤Real.pi-4*η;linarith [lt_of_not_ge j0]⟩
  by_cases j2 : 4*η≤2*continuumThresholdGridAngle η δ 2+α
  · exact ⟨2,j2,by have h := hGap 1;norm_num at h;change 2*continuumThresholdGridAngle η δ 2+α≤Real.pi-4*η;linarith [lt_of_not_ge j1]⟩
  exact ⟨3,hLast,by have h := hGap 2;norm_num at h;change 2*continuumThresholdGridAngle η δ 3+α≤Real.pi-4*η;linarith [lt_of_not_ge j2]⟩

theorem Molecule.ContinuumThresholdBound.mono {mol : Molecule}
    {W : ContinuumPhysicalH1→L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 0<R} {hQ : ∀ i,4*‖mol.position i‖+1≤R} {θ : ℝ→ℝ}
    {hθ : ContDiff ℝ ∞ θ} {hτ : ∀ r,|r*deriv θ r|≤1} {a θmin κ K κ' K' : ℝ}
    (h : mol.ContinuumThresholdBound W R hR hQ θ hθ hτ a θmin κ K)
    (hκ : κ'≤κ) (hK : K≤K') :
    mol.ContinuumThresholdBound W R hR hQ θ hθ hτ a θmin κ' K' := by
  intro ρ α hρ hρκ hα hα' E
  obtain ⟨hU,hEst⟩ := h ρ α hρ (hρκ.trans hκ) hα hα'
  refine ⟨hU,?_⟩
  intro v g hS hv
  obtain ⟨hKI,hMI,hBound⟩ := hEst v g hS hv
  exact ⟨hKI,hMI,hBound.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩

theorem Molecule.continuumThresholdGrid_uniform (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (R η δ S w : ℝ)
    (hR : 0<R) (hQ : ∀ i,4*‖mol.position i‖+1≤R)
    (h : ∀ j : Fin 4,
      let a := continuumThresholdGridAngle η δ j
      let θ := continuumTurningAngle R η S w a
      ∃ hθ : ContDiff ℝ ∞ θ,∃ hτ : ∀ r,|r*deriv θ r|≤1,
      ∃ κ K,0<κ ∧ 0<K ∧ mol.ContinuumThresholdBound W R hR hQ θ hθ hτ a (4*η) κ K) :
    ∃ κ K,0<κ ∧ 0<K ∧ ∀ j : Fin 4,
      let a := continuumThresholdGridAngle η δ j
      let θ := continuumTurningAngle R η S w a
      ∃ hθ : ContDiff ℝ ∞ θ,∃ hτ : ∀ r,|r*deriv θ r|≤1,
      mol.ContinuumThresholdBound W R hR hQ θ hθ hτ a (4*η) κ K := by
  classical
  choose hθ hτ κ K hκ hK hb using h
  let k := min (min (κ 0) (κ 1)) (min (κ 2) (κ 3))
  let D := max (max (K 0) (K 1)) (max (K 2) (K 3))
  have hk : 0<k := lt_min (lt_min (hκ 0) (hκ 1)) (lt_min (hκ 2) (hκ 3))
  have hD : 0<D := (hK 0).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hk' (j : Fin 4) : k≤κ j := by
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hD' (j : Fin 4) : K j≤D := by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨k,D,hk,hD,fun j=>⟨hθ j,hτ j,(hb j).mono (hk' j) (hD' j)⟩⟩

end MolecularGround
