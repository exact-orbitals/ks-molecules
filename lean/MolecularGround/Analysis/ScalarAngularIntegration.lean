module
public import MolecularGround.Analysis.ScalarRotationCommutator
open MeasureTheory
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma scalarRotation_integrable_inner {f g : E → H} (hf : IsTest f)
    (hg : Continuous g) : Integrable fun x => ⟪f x,g x⟫_ℝ := by
  refine (hf.smooth.continuous.inner hg).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.intro hf.compact.isCompact fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- The generators of the rotations are antisymmetric. -/
lemma scalarRotation_integration_by_parts {f g : E → H}
    (hf : IsTest f) (hg : ContDiff ℝ ∞ g) (i j : ι) :
    ∫ x, ⟪f x,angularRotation i j g x⟫_ℝ =
      -∫ x, ⟪angularRotation i j f x,g x⟫_ℝ := by
  let a : E → H := fun x => x i • f x
  let b : E → H := fun x => x j • f x
  have ha : IsTest a := hf.smul (angular_coord_smooth i)
  have hb : IsTest b := hf.smul (angular_coord_smooth j)
  have hA := integral_inner_partialDeriv (ha.smooth.differentiable (by simp))
    (hg.differentiable (by simp)) j
    (scalarRotation_integrable_inner (ha.partialDeriv j) hg.continuous)
    (scalarRotation_integrable_inner ha (contDiff_partialDeriv hg j).continuous)
    (scalarRotation_integrable_inner ha hg.continuous)
  have hB := integral_inner_partialDeriv (hb.smooth.differentiable (by simp))
    (hg.differentiable (by simp)) i
    (scalarRotation_integrable_inner (hb.partialDeriv i) hg.continuous)
    (scalarRotation_integrable_inner hb (contDiff_partialDeriv hg i).continuous)
    (scalarRotation_integrable_inner hb hg.continuous)
  have hleft : (fun x => ⟪f x,angularRotation i j g x⟫_ℝ) =
      fun x => ⟪a x,partialDeriv j g x⟫_ℝ - ⟪b x,partialDeriv i g x⟫_ℝ := by
    funext x
    simp [angularRotation,a,b,inner_sub_right,real_inner_smul_right,real_inner_smul_left]
  have hright : (fun x => ⟪angularRotation i j f x,g x⟫_ℝ) =
      fun x => ⟪partialDeriv j a x,g x⟫_ℝ - ⟪partialDeriv i b x,g x⟫_ℝ := by
    funext x
    dsimp only [a,b]
    rw [partialDeriv_smul ((angular_coord_smooth i).differentiable (by simp) x)
      (hf.smooth.differentiable (by simp) x),
      partialDeriv_smul ((angular_coord_smooth j).differentiable (by simp) x)
      (hf.smooth.differentiable (by simp) x),angular_coord_partial,angular_coord_partial]
    simp only [angularRotation,inner_sub_left,inner_add_left,real_inner_smul_left]
    by_cases h : i=j <;> simp [h,eq_comm] <;> ring
  rw [hleft,hright,integral_sub
    (scalarRotation_integrable_inner ha (contDiff_partialDeriv hg j).continuous)
    (scalarRotation_integrable_inner hb (contDiff_partialDeriv hg i).continuous),
    integral_sub (scalarRotation_integrable_inner (ha.partialDeriv j) hg.continuous)
      (scalarRotation_integrable_inner (hb.partialDeriv i) hg.continuous),hA,hB]
  ring

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma scalar_integrable_sum {κ : Type*} {s : Finset κ} {f : κ → E → ℝ}
    (h : ∀ k ∈ s, Integrable (f k)) : Integrable (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (h k (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

lemma scalar_integral_sum {κ : Type*} {s : Finset κ} {f : κ → E → ℝ}
    (h : ∀ k ∈ s, Integrable (f k)) :
    (∫ x,∑ k ∈ s,f k x) = ∑ k ∈ s,∫ x,f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    have ht : ∀ l ∈ s, Integrable (f l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [integral_add (h k (Finset.mem_insert_self _ _)) (scalar_integrable_sum ht),ih ht]

/-- Integration by parts for the angular Laplacian. The sum runs over ordered pairs, so it has the
factor `1/2`. -/
lemma scalarAngularLaplacian_integration_by_parts {f g : E → H}
    (hf : IsTest f) (hg : ContDiff ℝ ∞ g) :
    ∫ x, ⟪f x,angularLaplacian g x⟫_ℝ =
      -(1/2:ℝ)*∑ i,∑ j,∫ x, ⟪angularRotation i j f x,angularRotation i j g x⟫_ℝ := by
  unfold angularLaplacian
  simp only [real_inner_smul_right,inner_sum]
  rw [integral_const_mul,scalar_integral_sum]
  · have he (i : ι) : (∫ x,∑ j,⟪f x,angularRotation i j (angularRotation i j g) x⟫_ℝ) =
        -∑ j, ∫ x,⟪angularRotation i j f x,angularRotation i j g x⟫_ℝ := by
      rw [scalar_integral_sum]
      · simp only [scalarRotation_integration_by_parts hf (angularRotation_smooth hg i _),Finset.sum_neg_distrib]
      · intro j _
        exact scalarRotation_integrable_inner hf (angularRotation_smooth (angularRotation_smooth hg i j) i j).continuous
    simp_rw [he,Finset.sum_neg_distrib]
    ring
  · intro i _
    exact scalar_integrable_sum fun j _ => scalarRotation_integrable_inner hf
      (angularRotation_smooth (angularRotation_smooth hg i j) i j).continuous

end MolecularGround
