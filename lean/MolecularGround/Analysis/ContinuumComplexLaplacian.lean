module
public import MolecularGround.Analysis.RealComplexEmbedding
open Metric Set
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def continuumComplexLaplacian (F : EuclideanSpace ℂ ι → ℂ) (z : EuclideanSpace ℂ ι) : ℂ :=
  ∑ i : ι, iteratedFDeriv ℂ 2 F z (fun _ => EuclideanSpace.single i (1:ℂ))

/-- Scaling the real slice of a jointly holomorphic function multiplies
its Cartesian Laplacian by the square of the complex scaling. -/
theorem continuumComplexLaplacian_scaled_real (F : EuclideanSpace ℂ ι → ℂ)
    (S : Set (EuclideanSpace ℂ ι)) (hS : IsOpen S) (hF : AnalyticOnNhd ℂ F S)
    (a : ℂ) (x : EuclideanSpace ℝ ι) (hx : a • realEmbed x ∈ S) :
    Δ (fun y => F (a • realEmbed y)) x = a^2 * continuumComplexLaplacian F (a • realEmbed x) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι := a • realEmbed.toContinuousLinearMap
  let T := L ⁻¹' S
  have hT : IsOpen T := hS.preimage L.continuous
  have hxL : L x ∈ S := hx
  have hxT : x ∈ T := hxL
  have hCD : ContDiffOn ℝ 2 F S :=
    (hF.contDiffOn hS.uniqueDiffOn : ContDiffOn ℂ 2 F S).restrict_scalars ℝ
  have hCD' : ContDiffOn ℝ 2 (F ∘ L) T := hCD.comp L.contDiff.contDiffOn (fun _ hy => hy)
  have hWithin := L.iteratedFDerivWithin_comp_right hCD hS.uniqueDiffOn hT.uniqueDiffOn
    (x := x) hxT (i := 2) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn
      (hCD'.contDiffAt (hT.mem_nhds hxT)) hxT,
    iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
      (hCD.contDiffAt (hS.mem_nhds hxL)) hxL] at hWithin
  have hr := ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
    ((hF _ hxL).contDiffAt : ContDiffAt ℂ 2 F (L x))
  change (iteratedFDeriv ℂ 2 F (L x)).restrictScalars ℝ =
    iteratedFDeriv ℝ 2 F (L x) at hr
  change Δ (F ∘ L) x = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (F ∘ L) (EuclideanSpace.basisFun ι ℝ)]
  dsimp only
  rw [hWithin, ←hr, continuumComplexLaplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : (![EuclideanSpace.basisFun ι ℝ i, EuclideanSpace.basisFun ι ℝ i] :
      Fin 2 → EuclideanSpace ℝ ι) = fun _ => EuclideanSpace.single i (1:ℝ) := by
    funext j
    fin_cases j <;> simp
  rw [hv]
  change iteratedFDeriv ℂ 2 F (L x) (fun _ => a • realEmbed (EuclideanSpace.single i (1:ℝ))) =
    a^2 * iteratedFDeriv ℂ 2 F (a • realEmbed x) (fun _ => EuclideanSpace.single i (1:ℂ))
  simp only [realEmbed_single]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [L, smul_eq_mul]

end MolecularGround
