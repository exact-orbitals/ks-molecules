module
public import MolecularGround.Analysis.ContinuumAnnulusLogJoint
public import MolecularGround.Analysis.ContinuumAnnulusFixedScale
public import MolecularGround.Analysis.ContinuumAnnulusGrowth
open Set Metric Filter MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Fixed-width logarithmic plateau continuation, with the full angle and
energy dependence of the growth bound retained. The theorem concerns the
Cartesian molecular equation. -/
theorem continuumAnnulus_uniform_continuation_joint :
    ∃ K : ℝ, 1<K ∧ ∀ mol : Molecule, ∃ C : ℝ, 0<C ∧
      ∀ (ρ α β : ℝ) (E : ℂ), K ≤ ρ  →  |β| ≤ Real.pi  → 
      (∀ a,2*(4*‖mol.position a‖+1) ≤ ρ/K)  → 
      ∀ u₀ : R3 → ℂ,
      let Ω := continuumAnnulus (ρ/K) (K*ρ)
      MemLp u₀ 2 (volume.restrict Ω)  → 
      HasWeakLaplacianIn Ω u₀ (fun x=>mol.continuumPlateauRealCoefficient α E x*u₀ x)  → 
      let A := 1+Real.sqrt ρ+Real.sqrt ‖E‖*ρ
      ∃ (v : R3 → ℂ) (ε₀ : ℝ), 0<ε₀ ∧
        ContinuousOn v (continuumAnnulus (ρ/2) (2*ρ)) ∧
        (∀ y∈continuumAnnulus (ρ/2) (2*ρ),
          ∀ᵐ x, x∈ball y (ε₀*‖y‖)  →  u₀ x=v x) ∧
        ∃ F : ContinuumSphere → ℂ → ℂ,
          ContinuousOn (fun p : ContinuumSphere × ℂ => F p.1 p.2)
            (univ×ˢcontinuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β) ∧
          (∀ ω, AnalyticOnNhd ℂ (F ω) (continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β)) ∧
          (∀ (ω : ContinuumSphere) (t : ℝ), Real.log (ρ/2)<t → t<Real.log (2*ρ) → F ω t=v (Real.exp t • (ω:R3))) ∧
          ∀ ω z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β →
            ‖F ω z‖ ≤ C*A^2*Real.exp (C*|β| * A)*l2NormOn Ω u₀ := by
  obtain ⟨c₀,C₀,c,D,hc₀,hc₀16,hC₀,hc,hc16,hD,hcont⟩ := continuumAnnulus_log_continuation_joint
  let K := continuumPlateauWidth c
  have hK : 1<K := continuumPlateauWidth_gt_one c hc
  refine ⟨K,hK,fun mol=>?_⟩
  let Z := ∑ a,mol.charge a
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun a _=>(mol.charge_pos a).le
  let L := 16*Real.sqrt (1+6*Z*K+2*K^2)
  have hL : 0<L := by unfold L;positivity
  let p := 16*Real.log D/c
  have hp : 0 ≤ p := by unfold p;positivity [Real.log_nonneg hD]
  let C := 1+C₀*L^2*D^3+p*L
  have hD0 : 0<D := by linarith
  have hC : 0<C := by unfold C;positivity
  have hC1 : C₀*L^2*D^3 ≤ C := by unfold C; linarith [mul_nonneg hp hL.le]
  have hC2 : p*L ≤ C := by unfold C; linarith [show 0 ≤ C₀*L^2*D^3 by positivity]
  refine ⟨C,hC,fun ρ α β E hρ hβ hN u₀=>?_⟩
  intro Ω hu₀ hw₀ A
  let lo := ρ/K
  let hi := K*ρ
  have hρ0 : 0<ρ := (zero_lt_one.trans hK).trans_le hρ
  have hK0 : 0<K := zero_lt_one.trans hK
  have hlo : 0<lo := div_pos hρ0 hK0
  have hhi : 0<hi := mul_pos hK0 hρ0
  have hlo1 : 1 ≤ lo := (le_div_iff₀ hK0).2 (by simpa using hρ)
  let ε := continuumAnnulusEpsilon hi Z ‖E‖
  obtain ⟨hε,hε16,hsmall⟩ := continuumAnnulusEpsilon_bounds hi Z ‖E‖ hhi hZ (norm_nonneg E)
  let N := continuumTurnCount c ε β
  let δ := β/(N:ℝ)
  obtain ⟨hNp,hNδ,hδ,hstep⟩ := continuumTurnCount_angle c ε β hc hε hc16 hε16
  let a := Real.log (ρ/2)
  let b := Real.log (2*ρ)
  have hab : a<b := Real.log_lt_log (by positivity) (by linarith)
  have hGeom (y : R3) (hy : y∈continuumAnnulus lo hi) :
      (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
      2*(3*Z/‖y‖+‖E‖) ≤ 1/(ε*‖y‖)^2 :=
    ⟨fun a=>(hN a).trans hy.1.le,hsmall ‖y‖ (hlo.trans hy.1) hy.2.le⟩
  have hGeomF := continuumAnnulus_fixed_geometry c ε β ρ hc hε hε16 hβ hρ0
  have hFinal : continuumAnnulus (Real.exp a) (Real.exp b)⊆continuumAnnulusAt (lo*(1+2*ε)) (hi/(1+2*ε)) ε (N+1) := by
    unfold a b
    rw [Real.exp_log (by positivity),Real.exp_log (by positivity)]
    exact hGeomF
  obtain ⟨v,hvae,hF⟩ := hcont mol lo hi ε α δ a b E N hlo hhi hε hε16 hδ hstep hab hGeom hFinal u₀ hu₀ hw₀
  have hΩsub : continuumAnnulus (ρ/2) (2*ρ)⊆continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε)) := by
    have h := hGeomF.trans (continuumAnnulusAt_subset (lo*(1+2*ε)) (hi/(1+2*ε)) ε
      (by positivity) (by positivity) hε (Nat.zero_le (N+1)))
    simpa [continuumAnnulusAt] using h
  have hA : 0<A := by unfold A;positivity
  have hInv : ε⁻¹ ≤ L*A := continuumAnnulusEpsilon_inv_bound K Z ‖E‖ ρ hK0 hZ (norm_nonneg E) hρ0
  have hLoss := (continuumAnnulus_initial_loss lo ε hlo1 hε (by linarith)).trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ ε⁻¹) hInv 2)
  have hTurn := continuumAnnulus_turn_growth c ε β D hc hε hD
  have hExpArg : p*|β|/ε ≤ C*|β| * A := by
    calc
      _ = p*|β| * ε⁻¹ := by rw [div_eq_mul_inv]
      _  ≤  p*|β| *(L*A) := mul_le_mul_of_nonneg_left hInv (mul_nonneg hp (abs_nonneg _))
      _ = p*L*|β| * A := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (abs_nonneg _)) hA.le
  have hBound :
      C₀*(ε*lo)^(-(3:ℝ)/2)*l2NormOn Ω u₀*D^(N+1) ≤ 
        C*A^2*Real.exp (C*|β| * A)*l2NormOn Ω u₀ := by
    have hL2 : 0 ≤ l2NormOn Ω u₀ := l2NormOn_nonneg _ _
    have hT := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpArg) (pow_nonneg hD0.le 3)
    have hT' : D^(N+1) ≤ D^3*Real.exp (C*|β| * A) := hTurn.trans hT
    have hP := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLoss hC₀.le) hL2) hT' (pow_nonneg hD0.le _) (by positivity)
    calc
      _  ≤  _ := hP
      _ = (C₀*L^2*D^3)*A^2*Real.exp (C*|β| * A)*l2NormOn Ω u₀ := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)) (Real.exp_pos _).le) hL2
  refine ⟨v.value,c₀*ε,mul_pos hc₀ hε,v.smooth.continuousOn.mono hΩsub,?_,?_⟩
  · intro y hy
    have h := hvae y (hΩsub hy)
    simpa only [mul_assoc] using h
  · obtain ⟨F,hFC,hFa,hFr,hFb⟩ := hF
    rw [hNδ] at hFC hFa hFb
    exact ⟨F,hFC,hFa,hFr,fun ω z hz=>(hFb ω z hz).trans hBound⟩

end MolecularGround

