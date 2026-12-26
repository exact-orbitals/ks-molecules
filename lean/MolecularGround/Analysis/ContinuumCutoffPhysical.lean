module
public import MolecularGround.Analysis.ContinuumCutoffCommutator
public import MolecularGround.Analysis.ContinuumRadialPhase
public import MolecularGround.Analysis.ContinuumBilinearFormSymmetry
public import MolecularGround.Analysis.RadialWeight
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialCutoff_jet (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hB : IsBoundedSmooth (fun x : R3 => φ ‖x‖)) (v : ContinuumPhysicalH1) :
    ∃ w : ContinuumPhysicalH1, ∀ᵐ x, (fun i=>continuumPhysicalH1Jet i w x)=
      continuumCutoffJet (φ ‖x‖) ((deriv φ ‖x‖:ℝ):ℂ) (continuumDirection x)
        (fun i=>continuumPhysicalH1Jet i v x) := by
  let J := continuumPhysicalH1Jet
  let a : R3→ℝ := fun x=>φ ‖x‖
  let g := fun i=>J (some i) v
  have h := (continuumPhysicalH1Gradient v).mul hB
  obtain ⟨w,hw⟩ := continuumPhysicalH1Representative _ _ h
  have hg (i : Fin 3) := (continuumPhysicalH1Gradient w).gradient_ae_eq h hw i
  refine ⟨w,?_⟩
  filter_upwards [hw,ae_all_iff.2 hg,isRelative_id.ae_ne (0:R3)] with x hx hxi hx0
  have hxne : x≠0 := by simpa using hx0
  funext i
  cases i with
  | none => exact hx.trans (by simp [continuumCutoffJet,Complex.real_smul])
  | some i =>
    rw [hxi i]
    have hd : partialDeriv i a x = deriv φ ‖x‖ * continuumDirection x i := by
      unfold a
      rw [continuumRadialProfile_partialDeriv φ (hφ.differentiable (by simp)) i x hxne]
      unfold partialDeriv continuumDirection
      rw [fderiv_norm_apply hxne,EuclideanSpace.inner_single_right]
      simp [div_eq_mul_inv,mul_comm]
    simp [mulGradient,a,hd,continuumCutoffJet,Complex.real_smul,mul_assoc]

theorem continuumCutoffJet_star (a b : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ) :
    (fun i=>star (continuumCutoffJet a b dir v i))=
      continuumCutoffJet a b dir (fun i=>star (v i)) := by
  funext i
  cases i <;> simp [continuumCutoffJet,mul_comm]

theorem Molecule.continuumReducedDensity_cutoff_commutator (mol : Molecule)
    (R : ℝ) (θ τ : ℝ→ℝ) (E : ℂ) (x : R3) (a b : ℂ)
    (v w : ContinuumJetIndex→ℂ) (hx : x≠0) (hb : ‖x‖<R → b=0) :
    mol.continuumReducedPhysicalDensity R θ τ E x w
        (continuumCutoffJet a b (continuumDirection x) v)-
      mol.continuumReducedPhysicalDensity R θ τ E x
        (continuumCutoffJet a b (continuumDirection x) w) v =
      b/(2*continuumContourQP (θ ‖x‖) (τ ‖x‖))*
        ((∑ i : Fin 3,(continuumDirection x i:ℂ)*w (some i))*v none-
          w none*(∑ i : Fin 3,(continuumDirection x i:ℂ)*v (some i))) := by
  unfold Molecule.continuumReducedPhysicalDensity
  split
  · exact continuumContourDensity_cutoff_commutator mol _ _ _ _ _ _ _ _ _ (continuumDirection_sum_sq x hx)
  · rename_i hr
    rw [hb (lt_of_not_ge hr)]
    unfold continuumRadialJetPair continuumAngularJetPair continuumPhysicalRadialJetPair
    simp only [continuumCutoffJet,zero_mul,add_zero]
    have hl : (∑ i : Fin 3,(continuumDirection x i:ℂ)*(a*v (some i)))=
        a*(∑ i : Fin 3,(continuumDirection x i:ℂ)*v (some i)) := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    have hw : (∑ i : Fin 3,(continuumDirection x i:ℂ)*(a*w (some i)))=
        a*(∑ i : Fin 3,(continuumDirection x i:ℂ)*w (some i)) := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    have h1 : (∑ i : Fin 3,w (some i)*(a*v (some i)))=a*(∑ i : Fin 3,w (some i)*v (some i)) := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    have h2 : (∑ i : Fin 3,a*w (some i)*v (some i))=a*(∑ i : Fin 3,w (some i)*v (some i)) := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
    rw [hl,hw,h1,h2]
    ring

end MolecularGround
