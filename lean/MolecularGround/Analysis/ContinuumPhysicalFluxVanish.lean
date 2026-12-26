module
public import MolecularGround.Analysis.ContinuumRadialFluxIntegrable
public import MolecularGround.Analysis.ContinuumRadialFluxWeight
public import MolecularGround.Analysis.ContinuumRadialFluxVirial
open Set Metric MeasureTheory
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

def continuumPhysicalExteriorRadius (mol : Molecule) : ℝ := 1+8*∑ a,‖mol.position a‖

theorem continuumPhysicalExteriorRadius_ge (mol : Molecule) :
    1≤continuumPhysicalExteriorRadius mol := by
  unfold continuumPhysicalExteriorRadius
  have h : 0≤∑ a,‖mol.position a‖ := Finset.sum_nonneg fun _ _=>norm_nonneg _
  linarith

theorem continuumPhysicalExteriorRadius_nucleus (mol : Molecule) (a : Fin mol.numNuclei) :
    1+8*‖mol.position a‖≤continuumPhysicalExteriorRadius mol := by
  unfold continuumPhysicalExteriorRadius
  have h : ‖mol.position a‖≤∑ i,‖mol.position i‖ :=
    Finset.single_le_sum (f:=fun i=>‖mol.position i‖) (fun i _=>norm_nonneg _) (Finset.mem_univ a)
  linarith

theorem continuumPhysicalExterior_not_nuclear (mol : Molecule) (x : R3)
    (hx : continuumPhysicalExteriorRadius mol≤‖x‖) : x∉range mol.position := by
  rintro ⟨a,rfl⟩
  linarith [continuumPhysicalExteriorRadius_nucleus mol a,norm_nonneg (mol.position a)]

theorem continuumPhysicalPotential_exterior_bound (mol : Molecule) (b : ℝ) (x : R3)
    (hx : continuumPhysicalExteriorRadius mol≤‖x‖) :
    -2*((∑ a,mol.charge a)+b)≤continuumPhysicalPotential mol b x := by
  unfold continuumPhysicalPotential Molecule.potential
  have hd (a : Fin mol.numNuclei) : 1≤dist x (mol.position a) := by
    rw [dist_eq_norm]
    have h := norm_sub_norm_le x (mol.position a)
    linarith [continuumPhysicalExteriorRadius_nucleus mol a,norm_nonneg (mol.position a)]
  have hs : (∑ a,mol.charge a/dist x (mol.position a))≤∑ a,mol.charge a := by
    apply Finset.sum_le_sum
    intro a _
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hd a))).2
      (le_mul_of_one_le_right (mol.charge_pos a).le (hd a))
  linarith

/-- Integrable physical flux and its two nondecreasing weighted variants
force the radial mass to vanish on the entire exterior. -/
theorem continuumPhysicalFluxVanish (mol : Molecule) (hn : 0 < mol.numNuclei) (b : ℝ) (hb : 0≤b)
    (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (hH : HasH1Gradient u g)
    (hu : ContDiffOn ℝ ∞ u (range mol.position)ᶜ)
    (hEq : ∀ x∈(range mol.position)ᶜ,Δ u x=continuumPhysicalPotential mol b x • u x) :
    ∀ r∈Ioi (continuumPhysicalExteriorRadius mol),(continuumPhysicalRadialFluxData u (continuumPhysicalPotential mol b)).A r=0 := by
  let U := (range mol.position)ᶜ
  let V := continuumPhysicalPotential mol b
  let w := continuumPhysicalRadialFluxData u V
  let R := continuumPhysicalExteriorRadius mol
  let c := (∑ a,mol.charge a)/16
  let C := 2*((∑ a,mol.charge a)+b)
  let a := min c 1/4
  let k := continuumRadialFluxWeight a
  have hU : IsOpen U := (Set.finite_range _).isClosed.isOpen_compl
  have hV : ContDiffOn ℝ ∞ V U := continuumPhysicalPotential_smooth mol b
  have hR : 1≤R := continuumPhysicalExteriorRadius_ge mol
  have hRp : 0<R := by linarith
  have hExt (x : R3) (hx : R≤‖x‖) : x∈U := continuumPhysicalExterior_not_nuclear mol x hx
  have hC : 0≤C := by
    have hs : 0≤∑ a,mol.charge a := Finset.sum_nonneg fun i _=>(mol.charge_pos i).le
    unfold C
    positivity
  have hc : 0<c := by
    have hs : 0<∑ a,mol.charge a := Finset.sum_pos (fun i _=>mol.charge_pos i) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    unfold c
    positivity
  have ha : 0<a := div_pos (lt_min hc (by norm_num)) (by norm_num)
  have hFi : IntegrableOn (w.F (1/2)) (Ioi R) :=
    continuumRadialFlux_integrable u g hH V U hU hu hV hEq R C hR hC hExt
      (fun x hx=>by have h := continuumPhysicalPotential_exterior_bound mol b x hx; unfold C V; linarith only [h]) (fun x _=>continuumPhysicalPotential_nonpos mol b hb x)
  have hAi : IntegrableOn w.A (Ioi R) := continuumRadialFluxMass_integrable u hH.memLp V R hRp.le
  have hSphere (r : ℝ) (hr : r∈Ioi R) (dir : ContinuumSphere) : r • (dir:R3)∈U :=
    hExt _ (by rw [continuumSphereRay_norm r (hRp.trans hr).le];exact hr.le)
  have hId (r : ℝ) (hr : r∈Ioi R) := continuumRadialExteriorIdentities u V U hU hu hV hEq R hRp.le hExt r hr
  have hSign (r : ℝ) (hr : r∈Ioi R) :=
    continuumRadialFluxSigns u V U hU hu r (hSphere r hr) (fun dir=>continuumPhysicalPotential_nonpos mol b hb _)
  have hVir (r : ℝ) (hr : r∈Ioi R) :
      c*w.A r/r ≤ -(3/2)*w.P r-r*w.Q r ∧ c*w.A r/r ≤ -w.P r-r*w.Q r/2 := by
    have h (dir : ContinuumSphere) :
        let f := fun t : ℝ=>V (t • (dir:R3))
        (3/2)*f r+r*deriv f r ≤ -c/r ∧ f r+(r/2)*deriv f r ≤ -c/r := by
      have hdir : ‖(dir:R3)‖=1 := by simpa [mem_sphere,dist_zero_right] using dir.property
      exact continuumPhysicalPotential_ray_virial mol b hb (dir:R3) hdir r (hRp.trans hr) (fun i=>by linarith [continuumPhysicalExteriorRadius_nucleus mol i,hr.le])
    exact continuumRadialFluxVirial u V U hU hu hV r c (hRp.trans hr) (hSphere r hr) (fun dir=>(h dir).1) (fun dir=>(h dir).2)
  have hFd (r : ℝ) (hr : r∈Ioi R) :
      HasDerivAt (fun t=>t*w.F (1/2) t)
        ((1/2)*w.B r+(1/2)*w.C r/r^2-(3/2)*w.P r-r*w.Q r) r := by
    obtain ⟨hA,hB,hC,hP,hD⟩ := hId r hr
    convert w.firstFlux_deriv (1/2) r (hRp.trans hr) hA hB hC hP hD using 1 <;> ring
  have hFmono : MonotoneOn (fun t=>t*w.F (1/2) t) (Ioi R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r hr=>(hFd r hr).differentiableAt.continuousAt.continuousWithinAt)
    · intro r hr
      exact (hFd r (by simpa only [interior_Ioi] using hr)).differentiableAt.differentiableWithinAt
    intro r hr
    have hr' : r∈Ioi R := by simpa only [interior_Ioi] using hr
    rw [(hFd r hr').deriv]
    have hs := hSign r hr'
    have hv := (hVir r hr').1
    have hnon : 0≤c*w.A r/r := div_nonneg (mul_nonneg hc.le hs.1) (hRp.trans hr').le
    have hB : 0≤(1/2:ℝ)*w.B r := mul_nonneg (by norm_num) hs.2.1
    have hC : 0≤(1/2:ℝ)*w.C r/r^2 := div_nonneg (mul_nonneg (by norm_num) hs.2.2.1) (sq_nonneg _)
    linarith only [hv,hnon,hB,hC]
  have hHd (m : ℕ) (r : ℝ) (hr : r∈Ioi R) :
      HasDerivAt (fun t=>t^(2*m+2)*w.H k m t)
      (2*r^(2*m+1)*((2*(m:ℝ)+1)*w.Bm m r-r*k r*(w.D r+m*w.A r/r)-
        w.P r-r*w.Q r/2-(k r+r*deriv k r/2)*w.A r)) r := by
    obtain ⟨hA,hB,hC,hP,hD⟩ := hId r hr
    exact w.powerFlux_deriv k m r (hRp.trans hr) hA hB hC hP hD
      (continuumRadialFluxWeight_differentiableAt a r (hRp.trans hr))
  have hHmono (m : ℕ) : MonotoneOn (fun r=>r^(2*m+2)*w.H k m r) (Ioi R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r hr=>(hHd m r hr).differentiableAt.continuousAt.continuousWithinAt)
    · intro r hr
      exact (hHd m r (by simpa only [interior_Ioi] using hr)).differentiableAt.differentiableWithinAt
    intro r hr
    have hr' : r∈Ioi R := by simpa only [interior_Ioi] using hr
    rw [(hHd m r hr').deriv]
    have hs := hSign r hr'
    have hnon := continuumRadialPowerFlux_nonneg w c r (m:ℝ) hc (hR.trans hr'.le) (by positivity)
      hs.1 (hs.2.2.2.2 m).1 (hs.2.2.2.2 m).2 (hVir r hr').2
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hRp.trans hr').le _)) hnon
  have hkg (m : ℕ) : ∃ R₂ : ℝ,R≤R₂ ∧ ∀ r≥R₂,((m:ℝ)*(2*m+1)+(2*m+(1/2:ℝ))/2)/r^2≤k r :=
    continuumRadialFluxWeight_majorant a R _ ha
  exact w.exterior_zero k R (1/2) 0 hRp (by norm_num)
    (fun r hr=>(hSign r hr).1) (fun r hr=>(hSign r hr).2.2.2.1) hAi hFi
    (fun r hr=>(hId r hr).1) (fun m r hr=>(hSign r hr).2.2.2.2 m |>.1) hFmono
    (fun m _=>hHmono m) hkg

end MolecularGround
