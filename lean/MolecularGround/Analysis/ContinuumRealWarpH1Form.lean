module
public import MolecularGround.Analysis.ContinuumRealWarpH1Field
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def Molecule.continuumH1ReducedDensity (mol : Molecule) (E : ℂ) (u v : ContinuumPhysicalH1) (x : R3) : ℂ :=
  (1/2:ℂ)*continuumRadialJetPair ‖x‖ (continuumDirection x) (continuumH1FieldJet u x) (continuumH1FieldJet v x)+
  (1/2:ℂ)*continuumAngularJetPair (continuumDirection x) (continuumH1FieldJet u x) (continuumH1FieldJet v x)+
  (-(mol.potential x:ℂ)-E)*continuumH1FieldJet u x none*continuumH1FieldJet v x none

theorem Molecule.continuumH1ReducedDensity_measurable (mol : Molecule) (E : ℂ)
    (u v : ContinuumPhysicalH1) :
    Measurable (mol.continuumH1ReducedDensity E u v) := by
  unfold Molecule.continuumH1ReducedDensity continuumRadialJetPair continuumAngularJetPair
    continuumPhysicalRadialJetPair continuumH1FieldJet continuumDirection
  have hU (i : ContinuumJetIndex) := (Lp.stronglyMeasurable (continuumPhysicalH1Jet i u)).measurable
  have hV (i : ContinuumJetIndex) := (Lp.stronglyMeasurable (continuumPhysicalH1Jet i v)).measurable
  have hP : Measurable mol.potential := by unfold Molecule.potential;fun_prop
  fun_prop

theorem Molecule.continuumH1ReducedDensity_integrable_and_pairing
    (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (E : ℂ) (u v uc : ContinuumPhysicalH1)
    (huc : ∀ i : ContinuumJetIndex,(fun x=>star (continuumPhysicalH1Jet i uc x))=ᵐ[volume] fun x=>continuumH1FieldJet u x i) :
    Integrable (mol.continuumH1ReducedDensity E u v) volume ∧
    inner ℂ uc (continuumRealCoulombForm continuumPhysicalH1Jet W E v)=
      ∫ x,mol.continuumH1ReducedDensity E u v x := by
  let J := continuumPhysicalH1Jet
  let D := fun x => (1/2:ℂ)*continuumRadialJetPair ‖x‖ (continuumDirection x) (fun i=>star (J i uc x)) (fun i=>J i v x)+
      (1/2:ℂ)*continuumAngularJetPair (continuumDirection x) (fun i=>star (J i uc x)) (fun i=>J i v x)+
      (-(mol.potential x:ℂ)-E)*star (J none uc x)*J none v x
  have hD := continuumTotalContourForm_reduced_density_integral J W mol hW continuumPhysicalH1Gradient E continuumZeroCoefficients uc v D (by
    intro x hx
    unfold continuumFormDensity D continuumZeroCoefficients
    simp only [zero_mul,inner_zero_right,Finset.sum_const_zero,add_zero]
    simp_rw [continuumComplex_inner_eq_star,Complex.real_smul]
    unfold continuumAngularJetPair
    ring)
  have hUE := ae_all_iff.2 huc
  have hAE : D=ᵐ[volume] mol.continuumH1ReducedDensity E u v := by
    filter_upwards [hUE] with x hx
    unfold D Molecule.continuumH1ReducedDensity J
    simp_rw [hx]
    rfl
  refine ⟨hD.1.congr hAE,?_⟩
  rw [←integral_congr_ae hAE,←hD.2]
  unfold continuumTotalContourForm J
  rw [continuumZeroCoefficients_operator,add_zero]

theorem continuumWarpedH1FieldJet_inside (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hflat : ∀ r≤R,θ r=0) (u : ContinuumPhysicalH1) (x : R3) (hx : ‖x‖≤R) :
    continuumWarpedH1FieldJet θ σ u x=continuumH1FieldJet u x := by
  funext i
  cases i with
  | none => exact continuumRealWarp_eq_id θ σ R hflat _ x hx
  | some i =>
    simp only [continuumWarpedH1FieldJet,continuumH1FieldJet,continuumRealWarpGradient,
      continuumRealWarpGradValueCoeff,continuumRealWarpGradCrossCoeff]
    rw [continuumRealWarpScale_eq_one θ σ R hflat x hx,continuumRealWarpMap_eq_id θ σ R hflat x hx,
      continuumRealWarpTheta_deriv_zero θ hθ R ‖x‖ hflat hx]
    simp

theorem Molecule.continuumRealWarpH1Density_eq (mol : Molecule) (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (hN : ∀ a,4*‖mol.position a‖+1≤R)
    (E : ℂ) (u v : ContinuumPhysicalH1) (x : R3) :
    mol.continuumComplexReducedPhysicalDensity R (continuumRealWarpTheta θ σ) (continuumRealWarpTau θ σ) E x
      (continuumWarpedH1FieldJet θ σ u x) (continuumWarpedH1FieldJet θ σ v x)=
      continuumRealWarpCartesianFn θ σ (mol.continuumH1ReducedDensity E u v) x := by
  unfold Molecule.continuumComplexReducedPhysicalDensity
  by_cases hx : R≤‖x‖
  · rw [ite_eq_left hx]
    unfold continuumRealWarpTheta continuumRealWarpTau
    rw [continuumComplexContourQ_realWarp,continuumComplexContourQP_realWarp]
    let r := ‖x‖
    let L := continuumRealWarpScale θ σ x
    let X := continuumRealWarpMap θ σ x
    let q := continuumRealDistortion θ σ r
    let p := continuumRealDistortionSlope θ σ r
    let dir := continuumDirection x
    have hr : 0<r := hR.trans_le hx
    have hxn : x≠0 := norm_pos_iff.mp hr
    have hL : 0<L := continuumRealWarpScale_pos θ σ x
    have hq : q=L*r := by unfold q continuumRealDistortion L continuumRealWarpScale r;ring
    have hp' : p=L*(1+(σ*deriv θ r)*r) := by
      unfold p continuumRealDistortionSlope L continuumRealWarpScale r
      ring
    have hp : 0<p :=
      (show 0<Real.exp (-(|σ| * M))/2 by positivity).trans_le
        (continuumRealDistortion_slope_bounds θ σ r T M hT hM hsmall (hB r) (hτ r)).1
    have hφ : R≤q := by
      have hm := continuumRealDistortion_strictMono θ hθ σ T M hT hM hsmall hB hτ
      have he := continuumRealDistortion_eq_id θ σ R (hflat R le_rfl)
      rw [←he]
      exact hm.monotone hx
    have hX : X=q • dir := by
      unfold X continuumRealWarpMap
      rw [hq,mul_smul,continuumDirection_smul x hxn]
    have hdir := continuumDirection_norm x hxn
    have hqpos : 0<q := by rw [hq];positivity
    have hn : ‖X‖=q := by rw [hX,norm_smul,Real.norm_of_nonneg hqpos.le,hdir,mul_one]
    have hdX : continuumDirection X=dir := by
      unfold continuumDirection
      rw [hn,hX,smul_smul,inv_mul_cancel₀ hqpos.ne',one_smul]
    rw [continuumWarpedH1FieldJet_algebra θ σ u x,continuumWarpedH1FieldJet_algebra θ σ v x]
    have he := continuumWarpJet_density (L:ℂ) ((σ*deriv θ r:ℝ):ℂ) r q dir
        (continuumH1FieldJet u X) (continuumH1FieldJet v X)
        (mol.continuumRadialPotential dir (q:ℂ)) E (by exact_mod_cast hL.ne') hr.ne'
        (by exact_mod_cast (show L*(1+(σ*deriv θ r)*r)≠0 by rw [←hp'];exact hp.ne'))
        (continuumDirection_sumsq x hxn) (by exact_mod_cast hq)
    have he' : ((p:ℝ):ℂ) = (L:ℂ)*(1+((σ*deriv θ r:ℝ):ℂ)*(r:ℂ)) := by exact_mod_cast hp'
    change _=_
    unfold continuumRealWarpCartesianFn continuumRealWarpJacobian
    let K₀ := ((σ*deriv θ r*L:ℝ):ℂ)*(continuumH1FieldJet u X none+(L:ℂ)*(r:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*continuumH1FieldJet u X (some i)))
    let K₁ := ((σ*deriv θ r*L:ℝ):ℂ)*(continuumH1FieldJet v X none+(L:ℂ)*(r:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*continuumH1FieldJet v X (some i)))
    change continuumComplexReducedDensity r (q:ℂ) (p:ℂ) (mol.continuumRadialPotential dir (q:ℂ)) E dir
      (continuumWarpJet (L:ℂ) K₀ dir (continuumH1FieldJet u X)) (continuumWarpJet (L:ℂ) K₁ dir (continuumH1FieldJet v X)) =
      (L^2*p) • mol.continuumH1ReducedDensity E u v X
    rw [Complex.real_smul]
    push_cast
    rw [he']
    convert he using 1
    · simp [K₀,K₁,r,L,X,dir,Complex.ofReal_mul]
    · unfold Molecule.continuumH1ReducedDensity
      rw [hn,hdX,mol.continuumRadialPotential_real dir hdir q (fun a=>(hN a).trans hφ),←hX]
  · rw [ite_eq_right hx]
    have hNx := (lt_of_not_ge hx).le
    rw [continuumWarpedH1FieldJet_inside θ hθ σ R hflat u x hNx,
      continuumWarpedH1FieldJet_inside θ hθ σ R hflat v x hNx]
    unfold continuumRealWarpCartesianFn continuumRealWarpJacobian
    rw [continuumRealWarpScale_eq_one θ σ R hflat x hNx,continuumRealDistortionSlope_eq_one θ hθ σ R hflat ‖x‖ hNx,
      continuumRealWarpMap_eq_id θ σ R hflat x hNx]
    simp [Molecule.continuumH1ReducedDensity]

end MolecularGround
