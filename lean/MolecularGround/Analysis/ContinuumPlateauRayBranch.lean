module
public import MolecularGround.Analysis.ContinuumAnalyticLineIdentity
open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealEmbed_smul (t : ℝ) (x : R3) :
    continuumRealEmbed (t • x)=(t:ℂ) • continuumRealEmbed x := by
  ext i
  simp [continuumRealEmbed,Complex.real_smul]

theorem continuumDirection_pos_smul (t : ℝ) (ht : 0<t) (x : R3) (hx : x≠0) :
    ‖t • x‖⁻¹ • (t • x)=‖x‖⁻¹ • x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_inv_rev,smul_smul]
  rw [mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

/-- Identification of the joint Cartesian Coulomb branch with its radial
holomorphic restriction, on a disk of scalar dilations. -/
theorem Molecule.continuumCartesianPotential_ray (mol : Molecule) (y x : R3) (α ε : ℝ)
    (hy : 0<‖y‖) (hx : 0<‖x‖) (hε : 0<ε) (hε1 : ε≤1)
    (hN : ∀ a,4*‖mol.position a‖+1≤‖y‖)
    (hGeom : ∀ z∈ball (1:ℂ) ε,‖z • continuumRealEmbed x-continuumRealEmbed y‖≤‖y‖/16)
    (hRad : ∀ z∈ball (1:ℂ) ε,∀ a,4*‖mol.position a‖+1≤‖z*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))‖) :
    ∀ z∈ball (1:ℂ) ε,
      mol.continuumCartesianPotential y α (z • continuumRealEmbed x)=
      mol.continuumRadialPotential (‖x‖⁻¹ • x) (z*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) := by
  let U := ball (1:ℂ) ε
  let F := fun z : ℂ=>mol.continuumCartesianPotential y α (z • continuumRealEmbed x)
  let G := fun z : ℂ=>mol.continuumRadialPotential (‖x‖⁻¹ • x) (z*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I)))
  have hω : ‖‖x‖⁻¹ • x‖=1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    have ha := mol.continuumCartesianPotential_analytic y α (z • continuumRealEmbed x) hN (hGeom z hz)
    have hL : AnalyticAt ℂ (fun w : ℂ=>w • continuumRealEmbed x) z := analyticAt_id.smul analyticAt_const
    change AnalyticAt ℂ (mol.continuumCartesianPotential y α ∘ (fun w : ℂ=>w • continuumRealEmbed x)) z
    exact AnalyticAt.comp (f:=fun w : ℂ=>w • continuumRealEmbed x) ha hL
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    have hd := mol.continuumRadialPotential_differentiableAt (‖x‖⁻¹ • x) hω
      (z*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) (hRad z hz)
    have hL : DifferentiableAt ℂ (fun w : ℂ=>w*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) z := differentiableAt_id.mul_const _
    change DifferentiableWithinAt ℂ (mol.continuumRadialPotential (‖x‖⁻¹ • x) ∘
      (fun w : ℂ=>w*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I)))) U z
    exact (hd.comp z hL).differentiableWithinAt
  have hreal : ∀ᶠ t : ℝ in 𝓝 0,F (1+(t:ℂ) • (1:ℂ))=G (1+(t:ℂ) • (1:ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with t ht
    have ht' : |t|<ε := by simpa [mem_ball,Real.dist_eq,sub_zero] using ht
    have htpos : 0<1+t := by linarith [(abs_lt.mp ht').1]
    have hz : ((1+t:ℝ):ℂ)∈U := by
      change dist ((1+t:ℝ):ℂ) 1<ε
      rw [dist_eq_norm,Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
      exact ht'
    have hnorm : ‖(1+t) • x‖=(1+t)*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos htpos]
    have hR (a) : 4*‖mol.position a‖+1≤‖(1+t) • x‖ := by
      have hh := hRad ((1+t:ℝ):ℂ) hz a
      have hnormt : ‖((1+t:ℝ):ℂ)‖=1+t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos htpos]
      rw [norm_mul,norm_mul,hnormt,Complex.norm_real,Real.norm_of_nonneg hx.le] at hh
      have hrot : ‖Complex.exp ((α:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
      rwa [hrot,mul_one,←hnorm] at hh
    have hc := mol.continuumCartesianPotential_real y ((1+t) • x) α hy hR
    rw [continuumRealEmbed_smul,continuumDirection_pos_smul (1+t) htpos x (norm_ne_zero_iff.mp hx.ne'),hnorm] at hc
    simp only [F,G,smul_eq_mul,mul_one,←Complex.ofReal_add,Complex.ofReal_one] 
    push_cast at hc
    simpa only [mul_assoc] using hc
  intro z hz
  have he : 1+(z-1) • (1:ℂ)=z := by simp [smul_eq_mul]
  have h := continuumAnalytic_line_identity (convex_ball (1:ℂ) ε) hF hG 1 1 (mem_ball_self hε) hreal (z-1) (he.symm ▸ hz)
  simpa only [he] using h

end MolecularGround
