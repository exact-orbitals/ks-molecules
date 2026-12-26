module
public import MolecularGround.Analysis.PartialDeriv
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

/-- Ambient rotation field tangential to every sphere. -/
def angularRotation (i j : ι) (f : E → H) (x : E) : H :=
  x i • partialDeriv j f x - x j • partialDeriv i f x

def angularLaplacian (f : E → H) (x : E) : H :=
  (1/2:ℝ) • ∑ i,∑ j,angularRotation i j (angularRotation i j f) x

def radialEuler (f : E → H) (x : E) : H := ∑ i,x i • partialDeriv i f x

lemma angular_coord_smooth (i : ι) : ContDiff ℝ ∞ (fun x : E => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
lemma angular_coord_partial (i k : ι) (x : E) :
    partialDeriv k (fun y : E => y i) x = if i=k then 1 else 0 := by
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i)) x (EuclideanSpace.single k 1) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases h : i=k <;> simp [h,eq_comm]

lemma angularRotation_smooth {f : E → H} (hf : ContDiff ℝ ∞ f) (i j : ι) :
    ContDiff ℝ ∞ (angularRotation i j f) :=
  ((angular_coord_smooth i).smul (contDiff_partialDeriv hf j)).sub ((angular_coord_smooth j).smul (contDiff_partialDeriv hf i))

lemma angularRotation_partial {f : E → H} (hf : ContDiff ℝ ∞ f) (i j k : ι) (x : E) :
    partialDeriv k (angularRotation i j f) x =
      x i • partialDeriv k (partialDeriv j f) x - x j • partialDeriv k (partialDeriv i f) x +
      (if i=k then (1:ℝ) else 0) • partialDeriv j f x -
      (if j=k then (1:ℝ) else 0) • partialDeriv i f x := by
  have hi := angular_coord_smooth (ι := ι) i
  have hj := angular_coord_smooth (ι := ι) j
  have hi' := contDiff_partialDeriv hf i
  have hj' := contDiff_partialDeriv hf j
  let u := fun y : E => y i • partialDeriv j f y
  let v := fun y : E => y j • partialDeriv i f y
  have hu : DifferentiableAt ℝ u x := (hi.smul hj').differentiable (by simp) x
  have hv : DifferentiableAt ℝ v x := (hj.smul hi').differentiable (by simp) x
  have he : partialDeriv k (angularRotation i j f) x = partialDeriv k u x - partialDeriv k v x := by
    unfold partialDeriv
    change fderiv ℝ (fun y => u y-v y) x _ = _
    rw [fderiv_fun_sub hu hv,sub_apply]
  rw [he]
  dsimp only [u,v]
  rw [partialDeriv_smul (hi.differentiable (by simp) x) (hj'.differentiable (by simp) x),
    partialDeriv_smul (hj.differentiable (by simp) x) (hi'.differentiable (by simp) x),angular_coord_partial,angular_coord_partial]
  abel

lemma angularRotation_square {f : E → H} (hf : ContDiff ℝ ∞ f) (i j : ι) (x : E) :
    angularRotation i j (angularRotation i j f) x =
      (x i)^2 • partialDeriv j (partialDeriv j f) x +
      (x j)^2 • partialDeriv i (partialDeriv i f) x -
      (x i*x j) • partialDeriv j (partialDeriv i f) x -
      (x i*x j) • partialDeriv i (partialDeriv j f) x -
      x i • partialDeriv i f x - x j • partialDeriv j f x +
      (if i=j then x i • partialDeriv j f x+x j • partialDeriv i f x else 0) := by
  change x i • partialDeriv j (angularRotation i j f) x - x j • partialDeriv i (angularRotation i j f) x = _
  rw [angularRotation_partial hf i j j x,angularRotation_partial hf i j i x]
  by_cases hij : i=j
  · subst j
    simp
    module
  · simp only [hij,Ne.symm hij,if_false,if_true,one_smul,zero_smul,zero_add,sub_zero,add_zero]
    module

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

/-- The polar decomposition of the Cartesian Laplacian, before replacing
the Euler field by the derivative in the radius. -/
lemma angularLaplacian_eq {f : E → H} (hf : ContDiff ℝ ∞ f) (x : E) :
    angularLaplacian f x =
      ‖x‖^2 • Δ f x - (∑ i,∑ j,(x i*x j) • partialDeriv i (partialDeriv j f) x) -
      ((Fintype.card ι : ℝ)-1) • radialEuler f x := by
  let A := ∑ i,∑ j,(x i)^2 • partialDeriv j (partialDeriv j f) x
  let B := ∑ i,∑ j,(x j)^2 • partialDeriv i (partialDeriv i f) x
  let C := ∑ i,∑ j,(x i*x j) • partialDeriv j (partialDeriv i f) x
  let D := ∑ i,∑ j,(x i*x j) • partialDeriv i (partialDeriv j f) x
  let P := ∑ i,∑ _j : ι,x i • partialDeriv i f x
  let Q := ∑ _i : ι,∑ j,x j • partialDeriv j f x
  let Z := ∑ i,∑ j,(if i=j then x i • partialDeriv j f x+x j • partialDeriv i f x else 0)
  have hA : A = ‖x‖^2 • Δ f x := by
    unfold A
    simp only [← Finset.smul_sum,← Finset.sum_smul,← laplacian_eq_sum_partialDeriv hf]
    have h := EuclideanSpace.norm_sq_eq x
    simpa [Real.norm_eq_abs,sq_abs] using congrArg (fun r : ℝ => r • Δ f x) h.symm
  have hB : B = A := by unfold A B; rw [Finset.sum_comm]
  have hC : C = D := by
    unfold C D
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hP : P = (Fintype.card ι : ℝ) • radialEuler f x := by
    unfold P radialEuler
    simp only [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum]
  have hQ : Q = P := by unfold Q P; rw [Finset.sum_comm]
  have hZ : Z = (2:ℝ) • radialEuler f x := by
    unfold Z radialEuler
    simp only [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),← two_smul ℝ,← Finset.smul_sum]
  unfold angularLaplacian
  have he : (∑ i,∑ j,angularRotation i j (angularRotation i j f) x) =
      A+B-C-D-P-Q+Z := by
    simp only [angularRotation_square hf,Finset.sum_sub_distrib,Finset.sum_add_distrib,A,B,C,D,P,Q,Z]
  rw [he,hB,hA,hC,hQ,hP,hZ]
  module

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma angular_ray_deriv {f : E → H} (hf : ContDiff ℝ ∞ f) (dir : E) (r : ℝ) :
    deriv (fun t : ℝ => f (t • dir)) r = ∑ i,dir i • partialDeriv i f (r • dir) := by
  have h := ((hf.differentiable (by simp) (r • dir)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const dir))
  have h' : HasDerivAt (fun t : ℝ => f (t • dir)) (fderiv ℝ f (r • dir) dir) r := by
    simpa only [id_eq,one_smul,Function.comp_def] using h
  rw [h'.deriv,fderiv_apply_eq_sum]

lemma angular_ray_second {f : E → H} (hf : ContDiff ℝ ∞ f) (dir : E) (r : ℝ) :
    deriv (deriv (fun t : ℝ => f (t • dir))) r =
      ∑ i,∑ j,(dir i*dir j) • partialDeriv i (partialDeriv j f) (r • dir) := by
  have he : deriv (fun t : ℝ => f (t • dir)) = fun t => ∑ j,dir j • partialDeriv j f (t • dir) :=
    funext (angular_ray_deriv hf dir)
  rw [he]
  have hder (j : ι) : HasDerivAt (fun t : ℝ => dir j • partialDeriv j f (t • dir))
      (dir j • (∑ i,dir i • partialDeriv i (partialDeriv j f) (r • dir))) r := by
    have h := ((contDiff_partialDeriv hf j).differentiable (by simp) (r • dir)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const dir)
    have h' : HasDerivAt (fun t : ℝ => partialDeriv j f (t • dir)) (fderiv ℝ (partialDeriv j f) (r • dir) dir) r := by
      simpa only [id_eq,one_smul,Function.comp_def] using h
    change HasDerivAt ((dir j) • (fun t : ℝ => partialDeriv j f (t • dir))) _ r
    simpa only [fderiv_apply_eq_sum] using h'.const_smul (dir j)
  have hsum := (HasDerivAt.sum (u := Finset.univ) fun j _ => hder j).deriv
  have he' : (∑ j,fun t : ℝ => dir j • partialDeriv j f (t • dir)) = fun t => ∑ j,dir j • partialDeriv j f (t • dir) := by funext t; simp [Finset.sum_apply]
  rw [he'] at hsum
  rw [hsum]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The Laplacian in polar coordinates. -/
lemma scalar_polar_laplacian {f : E → H} (hf : ContDiff ℝ ∞ f) (dir : E)
    (hdir : ‖dir‖=1) {r : ℝ} (hr : 0 < r) :
    Δ f (r • dir) =
      deriv (deriv (fun t : ℝ => f (t • dir))) r +
      (((Fintype.card ι : ℝ)-1)/r) • deriv (fun t : ℝ => f (t • dir)) r +
      (1/r^2:ℝ) • angularLaplacian f (r • dir) := by
  have he := angularLaplacian_eq hf (r • dir)
  rw [norm_smul,Real.norm_of_nonneg hr.le,hdir,mul_one] at he
  have hE : radialEuler f (r • dir) = r • deriv (fun t : ℝ => f (t • dir)) r := by
    rw [angular_ray_deriv hf dir]
    simp only [radialEuler,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  have hS : (∑ i,∑ j,((r • dir) i*(r • dir) j) • partialDeriv i (partialDeriv j f) (r • dir)) =
      r^2 • deriv (deriv (fun t : ℝ => f (t • dir))) r := by
    rw [angular_ray_second hf dir]
    simp only [PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by congr 1; ring
  rw [hE,hS] at he
  rw [he]
  simp only [smul_sub,smul_smul]
  have hr2 : (1/r^2:ℝ)*r^2 = 1 := by field_simp
  have hrr : (1/r^2:ℝ)*(((Fintype.card ι:ℝ)-1)*r) = ((Fintype.card ι:ℝ)-1)/r := by field_simp
  rw [hr2,hrr,one_smul]
  simp

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma angularRotation_smul {f : E → H} {a : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) (i j : ι) (x : E) :
    angularRotation i j (fun y => a y • f y) x =
      a x • angularRotation i j f x + angularRotation i j a x • f x := by
  unfold angularRotation
  rw [partialDeriv_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x),
    partialDeriv_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [smul_eq_mul,smul_add,smul_sub,smul_smul,sub_smul]
  module

lemma angularRotation_add {f g : E → H} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i j : ι) (x : E) :
    angularRotation i j (fun y => f y+g y) x = angularRotation i j f x+angularRotation i j g x := by
  unfold angularRotation
  rw [partialDeriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    partialDeriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [smul_add]
  abel

end MolecularGround
