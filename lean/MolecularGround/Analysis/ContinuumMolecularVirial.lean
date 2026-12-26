module
public import MolecularGround.Analysis.ContinuumCoulombRadialVirial
public import MolecularGround.Analysis.ContinuumRadialFluxSigns
open Set Filter Metric
open scoped InnerProductSpace ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumPhysicalPotential (mol : Molecule) (b : ℝ) (x : R3) : ℝ :=
  -2*(mol.potential x+b)

theorem continuumPhysicalPotential_nonpos (mol : Molecule) (b : ℝ) (hb : 0≤b) (x : R3) :
    continuumPhysicalPotential mol b x≤0 := by
  unfold continuumPhysicalPotential Molecule.potential
  have h : 0≤∑ a,mol.charge a / dist x (mol.position a) :=
    Finset.sum_nonneg fun i _=>div_nonneg (mol.charge_pos i).le dist_nonneg
  linarith

theorem continuumPhysicalPotential_smooth (mol : Molecule) (b : ℝ) :
    ContDiffOn ℝ ∞ (continuumPhysicalPotential mol b) (range mol.position)ᶜ := by
  unfold continuumPhysicalPotential Molecule.potential
  apply contDiffOn_const.mul
  apply ContDiffOn.add _ contDiffOn_const
  apply ContDiffOn.sum
  intro i hi x hx
  have hx' : x-mol.position i ≠ 0 := sub_ne_zero.mpr (fun h=>hx ⟨i,h.symm⟩)
  have hn : ContDiffAt ℝ ∞ (fun y : R3=>dist y (mol.position i)) x := by
    simp only [dist_eq_norm]
    exact (contDiffAt_norm ℝ hx').comp x (contDiff_id.sub contDiff_const).contDiffAt
  exact (contDiffAt_const.div hn (dist_ne_zero.mpr (sub_ne_zero.mp hx'))).contDiffWithinAt

theorem continuumPhysicalOneCentre_ray (Z : ℝ) (dir R : R3) (hdir : ‖dir‖=1) (r : ℝ) (hr : 0≤r) :
    continuumOneCentreRadial Z (inner ℝ dir R) (‖R‖^2) r =
       -Z/dist (r • dir) R := by
  have hs : ‖r • dir-R‖^2 = r^2-2*inner ℝ dir R*r+‖R‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hr,hdir,mul_one,inner_smul_left]
    simp
    ring
  unfold continuumOneCentreRadial
  rw [←hs,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),dist_eq_norm]

theorem continuumPhysicalOneCentre_differentiable (Z : ℝ) (dir R : R3) (hdir : ‖dir‖=1) (r : ℝ)
    (hr : 0<r) (hR : 8*‖R‖≤r) :
    DifferentiableAt ℝ (continuumOneCentreRadial Z (inner ℝ dir R) (‖R‖^2)) r := by
  have hne : r • dir ≠ R := by
    intro h
    have hn := congrArg norm h
    rw [norm_smul,Real.norm_of_nonneg hr.le,hdir,mul_one] at hn
    linarith
  have hD : 0 < r^2-2*inner ℝ dir R*r+‖R‖^2 := by
    have hs : ‖r • dir-R‖^2 = r^2-2*inner ℝ dir R*r+‖R‖^2 := by
      rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hr.le,hdir,mul_one,inner_smul_left]
      simp
      ring
    rw [←hs]
    exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  unfold continuumOneCentreRadial
  have hs : DifferentiableAt ℝ (fun t : ℝ=>Real.sqrt (t^2-2*inner ℝ dir R*t+‖R‖^2)) r :=
    (Real.hasDerivAt_sqrt hD.ne').differentiableAt.comp r (show DifferentiableAt ℝ (fun t : ℝ=>t^2-2*inner ℝ dir R*t+‖R‖^2) r by fun_prop)
  exact (differentiableAt_const (-Z)).fun_div hs (Real.sqrt_pos.2 hD).ne'

theorem continuumPhysicalPotential_ray_virial (mol : Molecule) (b : ℝ) (hb : 0≤b) (dir : R3)
    (hdir : ‖dir‖=1) (r : ℝ) (hr : 0<r) (hR : ∀ a,8*‖mol.position a‖≤r) :
    let V := fun t : ℝ=>continuumPhysicalPotential mol b (t • dir)
    let c := (∑ a,mol.charge a)/16
    (3/2)*V r+r*deriv V r ≤ -c/r ∧ V r+(r/2)*deriv V r≤ -c/r := by
  intro V c
  let v := fun a=>continuumOneCentreRadial (mol.charge a) (inner ℝ dir (mol.position a)) (‖mol.position a‖^2)
  have hd (a : Fin mol.numNuclei) := continuumPhysicalOneCentre_differentiable (mol.charge a) dir (mol.position a) hdir r hr (hR a)
  have hE : V =ᶠ[𝓝 r] (fun t=>2*(∑ a,v a t)-2*b) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    unfold V continuumPhysicalPotential Molecule.potential
    have he (a : Fin mol.numNuclei) : v a t=-(mol.charge a/dist (t • dir) (mol.position a)) := by
      unfold v
      rw [continuumPhysicalOneCentre_ray _ _ _ hdir _ ht.le,neg_div]
    simp only [he,Finset.sum_neg_distrib]
    ring
  have hv : V r=2*(∑ a,v a r)-2*b := hE.eq_of_nhds
  have hder : deriv V r=2*(∑ a,deriv (v a) r) := by
    rw [hE.deriv.eq_of_nhds]
    have hs : HasDerivAt (fun t=>∑ a,v a t) (∑ a,deriv (v a) r) r :=
      HasDerivAt.fun_sum (u:=Finset.univ) fun a _=>(hd a).hasDerivAt
    exact ((hs.const_mul 2).sub_const (2*b)).deriv
  have hF (a : Fin mol.numNuclei) :
      (3/2)*v a r+r*deriv (v a) r≤ -mol.charge a/(32*r) := by
    apply (continuumOneCentreRadial_virial _ _ _ _ r (mol.charge_pos a) (norm_nonneg _)
      _ rfl hr (hR a)).1
    have h := abs_real_inner_le_norm dir (mol.position a)
    rwa [hdir,one_mul] at h
  have hG (a : Fin mol.numNuclei) :
      v a r+(r/2)*deriv (v a) r≤ -mol.charge a/(32*r) := by
    apply (continuumOneCentreRadial_virial _ _ _ _ r (mol.charge_pos a) (norm_nonneg _)
      _ rfl hr (hR a)).2
    have h := abs_real_inner_le_norm dir (mol.position a)
    rwa [hdir,one_mul] at h
  have hFS := Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>hF a)
  have hGS := Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>hG a)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_div] at hFS hGS
  rw [hv,hder]
  rw [Finset.sum_neg_distrib] at hFS hGS
  have he : -(∑ a,mol.charge a)/(32*r) = -c/r/2 := by unfold c;ring
  rw [he] at hFS hGS
  constructor <;> linarith [hFS,hGS]

end MolecularGround
