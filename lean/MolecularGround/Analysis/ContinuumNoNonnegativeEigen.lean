module
public import MolecularGround.Analysis.ContinuumPhysicalFluxVanish
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Vanishing of the integrated reduced radial mass on a tail implies
pointwise exterior zero for a continuous physical state. -/
theorem continuumRadialMass_exterior_zero (u : R3 → ℂ) (V : R3 → ℝ) (hu : Continuous u)
    (hL : MemLp u 2 volume) (R : ℝ) (hR : 0≤R)
    (hA : ∀ r∈Ioi R,(continuumPhysicalRadialFluxData u V).A r=0) :
    ∀ x:R3,R<‖x‖ → u x=0 := by
  let U := {x:R3 | R<‖x‖}
  let F := U.indicator (fun x:R3=>‖u x‖^2)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hF : Integrable F volume := (hL.integrable_norm_pow two_ne_zero).indicator hU.measurableSet
  have hF0 : ∀ x,0≤F x := fun x=>Set.indicator_nonneg (fun y _=>sq_nonneg _) _
  have hFi := continuum_integrable_polar_reduced F hF
  let ν := Measure.comap (Subtype.val : ContinuumRadius → ℝ) volume
  have hInt : ∫ x,F x = 0 := by
    rw [continuum_integral_polar F,continuumPolarMeasure_density]
    let d := fun p : ContinuumPolar=>ENNReal.ofReal ((p.2:ℝ)^2)
    have hd : Measurable d := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
    have hdtop : ∀ᵐ p ∂continuumReducedPolarMeasure,d p<⊤ := Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
    change (∫ p,F (continuumPolarPoint p) ∂continuumReducedPolarMeasure.withDensity d)=0
    rw [integral_withDensity_eq_integral_toReal_smul hd hdtop]
    have he : (fun p : ContinuumPolar=>(d p).toReal • F (continuumPolarPoint p))=
        fun p=>(p.2:ℝ)^2*F ((p.2:ℝ) • (p.1:R3)) := by
      funext p
      rw [continuumPolarPoint_smul]
      unfold d
      simp [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    rw [he]
    change (∫ p : ContinuumPolar,(p.2:ℝ)^2*F ((p.2:ℝ) • (p.1:R3)) ∂continuumSphereMeasure.prod ν)=0
    change Integrable _ (continuumSphereMeasure.prod ν) at hFi
    rw [integral_prod_symm _ hFi]
    have hslice (r : ContinuumRadius) : (∫ dir : ContinuumSphere,(r:ℝ)^2*F ((r:ℝ) • (dir:R3)) ∂continuumSphereMeasure)=0 := by
      by_cases hr : R<(r:ℝ)
      · have hA' := hA r hr
        rw [show (∫ dir : ContinuumSphere,(r:ℝ)^2*F ((r:ℝ) • (dir:R3)) ∂continuumSphereMeasure)=
            (continuumPhysicalRadialFluxData u V).A r by
          change _=continuumSpherePair (continuumEigenRadialValue u r) (continuumEigenRadialValue u r)
          rw [continuumSpherePair_self]
          apply integral_congr_ae
          filter_upwards [] with dir
          have hm : (r:ℝ) • (dir:R3)∈U := by
            change R<‖(r:ℝ) • (dir:R3)‖
            rw [continuumSphereRay_norm _ r.property.le]
            exact hr
          unfold F continuumEigenRadialValue
          rw [Set.indicator_of_mem hm,norm_smul,Real.norm_of_nonneg r.property.le,mul_pow]]
        exact hA'
      · apply integral_eq_zero_of_ae
        filter_upwards [] with dir
        have hm : (r:ℝ) • (dir:R3)∉U := by
          change ¬R<‖(r:ℝ) • (dir:R3)‖
          rwa [continuumSphereRay_norm _ r.property.le]
        unfold F
        rw [Set.indicator_of_notMem hm,mul_zero]
        rfl
    simp only [hslice,integral_zero]
  have hzero : F=ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hF0) hF).1 hInt
  have hu0 : u=ᵐ[volume.restrict U] (fun _=>0) := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hzero] with x hx hxU
    have hx' : ‖u x‖^2=0 := by simpa [F,hxU] using hx
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).1 hx')
  have he : EqOn u (fun _=>0) U := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=U) _ hU hu.continuousOn continuous_const.continuousOn
    exact hu0
  intro x hx
  exact he hx

/-- A nonempty positive-charge Coulomb molecule has no nonnegative
one-electron L² eigenstate. The shifted inverse provides H²; the
radial flux argument provides exterior vanishing; physical analytic unique
continuation excludes the state. -/
theorem continuumNoNonnegativeEigen (mol : Molecule) (hn : 0 < mol.numNuclei) (b : ℝ) (hb : 0≤b) :
    ¬∃ u,IsBoundState mol b u := by
  rintro ⟨u,hu⟩
  obtain ⟨c₀,hc₀,hB⟩ := exists_isShiftedInverse mol
  obtain ⟨B,hB⟩ := hB c₀ le_rfl
  obtain ⟨g,hH⟩ := hu.hasH2_of_inverse hB
  obtain ⟨hS,hEq⟩ := continuumPhysicalEigen_classical mol b u hu.continuous g hH
  have hA := continuumPhysicalFluxVanish mol hn b hb u g hH.hasH1Gradient hS hEq
  let R := continuumPhysicalExteriorRadius mol
  have hR : 0≤R := by linarith [continuumPhysicalExteriorRadius_ge mol]
  have hzero := continuumRadialMass_exterior_zero u (continuumPhysicalPotential mol b) hu.continuous hu.memLp R hR hA
  let z : R3 := EuclideanSpace.single (0:Fin 3) (R+1)
  have hz : R<‖z‖ := by
    unfold z
    rw [EuclideanSpace.single,PiLp.norm_single,Real.norm_of_nonneg (by linarith)]
    linarith
  have hnuc : z∉range mol.position := continuumPhysicalExterior_not_nuclear mol z hz.le
  exact hu.not_exterior_zero_of_inverse hB z hnuc (by
    have hO : IsOpen {x:R3 | R<‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hO.mem_nhds hz] with x hx
    exact hzero x hx)

end MolecularGround
