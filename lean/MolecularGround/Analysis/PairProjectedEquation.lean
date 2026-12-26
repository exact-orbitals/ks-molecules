module
public import MolecularGround.Analysis.PairBidegreeZeros
public import MolecularGround.Analysis.OneElectronSourceWeight
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Full source of a given raw bidegree, with the sign appropriate to
(h-b)u=f. This expression is exactly the coefficient identity. -/
def SecondExpansion.bidegreeSource (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U : Config 1) (y : Config 1) : ℂ :=
  -((∑ s∈Finset.range J, A.amplitude j l X •
      mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U) +
      ((∑ i : Fin j, (∑ ν : Fin m,multipole (j-i.val-1) (pos X ν) (pos U 0)) •
        (if 0<J then E.doubleTerm i.val (J-1) l l₀ X U y else 0)) +
      ∑ i : Fin j, if j-i.val ≤ J then
        mol.tagOperator D (j-i.val) (pos y) (E.doubleOuterFunction i.val (J-(j-i.val)) l l₀ X U y) X else 0))

lemma SecondExpansion.doubleTerm_memLp (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U : Config 1) :
    MemLp (E.doubleTerm j J l l₀ X U) 2 volume := by
  unfold doubleTerm
  exact memLp_finsetSum _ fun a _ => (E.innerTerm_memLp ⟨j,a⟩ J l₀ U).const_mul _

/-- The total-order zero source vanishes for every first index; the proof
uses both earlier-order and earlier-grade zero families. -/
lemma SecondExpansion.bidegreeSource_zero (E : SecondExpansion B W slow)
    (j : ℕ) (l l₀ : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    E.bidegreeSource j slow.index l l₀ X U =ᵐ[volume] 0 := by
  have h1 := ae_all_iff.2 (fun s : Fin slow.index =>
    E.innerOperator_zero j s (slow.index-s) (Or.inr s.isLt) l l₀ X hU)
  have h2 : ∀ᵐ y : Config 1, ∀ i : Fin j, (if 0<slow.index then
      E.doubleTerm i.val (slow.index-1) l l₀ X U y else 0)=0 := by
    by_cases h : 0<slow.index
    · have hh := ae_all_iff.2 (fun i : Fin j=> E.doubleTerm_zero i (slow.index-1) (Or.inr (by omega)))
      filter_upwards [hh] with y hy i
      simp only [if_pos h]
      exact hy i l l₀ X U hU
    · simp [h]
  have h3 : ∀ᵐ y : Config 1, ∀ i : Fin j, (if j-i.val ≤ slow.index then
      mol.tagOperator D (j-i.val) (pos y)
        (E.doubleOuterFunction i.val (slow.index-(j-i.val)) l l₀ X U y) X else 0)=0 := by
    have hh (i : Fin j) : ∀ᵐ y : Config 1, (if j-i.val ≤ slow.index then
      mol.tagOperator D (j-i.val) (pos y)
        (E.doubleOuterFunction i.val (slow.index-(j-i.val)) l l₀ X U y) X else 0)=0 := by
      split_ifs with hi
      · exact E.outerOperator_zero i (slow.index-(j-i.val)) (j-i.val)
          (Or.inr (by have := i.isLt; omega)) l l₀ X hU
      · simp
    exact ae_all_iff.2 hh
  filter_upwards [h1,h2,h3] with y hy1 hy2 hy3
  unfold bidegreeSource
  have he1 : (∑ s∈Finset.range slow.index,A.amplitude j l X •
      mol.tagOperator slow.rate (slow.index-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U)=0 :=
    Finset.sum_eq_zero fun s hs=>by rw [hy1 ⟨s,Finset.mem_range.1 hs⟩,smul_zero]
  simp only [he1,hy2,hy3,smul_zero,Finset.sum_const_zero,add_zero,neg_zero,Pi.zero_apply]

/-- Total-bidegree equation in ordinary Cartesian coordinates,
ready for the weighted reduced inverse and level projection. -/
theorem SecondExpansion.bidegree_weak (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) (hf : MemLp (E.bidegreeSource j J l l₀ X U) 2 volume) :
    IsWeakSolution mol ((L+1/2*slow.rate^2:ℝ):ℂ)
      (E.doubleTerm j J l l₀ X U ∘ oneConfig)
      (E.bidegreeSource j J l l₀ X U ∘ oneConfig) := by
  apply (isWeakSolution_iff ((E.doubleTerm_memLp j J l l₀ X U).comp_measurePreserving oneConfig.measurePreserving)
    (hf.comp_measurePreserving oneConfig.measurePreserving)).2
  intro η hη
  let ζ := fun y => η (oneConfig.symm y)
  have hζ : IsTest ζ := ⟨hη.smooth.comp oneConfig.symm.contDiff,
    hη.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
  have h := E.bidegree_equation hC hm j J l l₀ hX hU hζ
  have he (x : R3) : mol.hamiltonian ζ (oneConfig x) = mol.oneElectron η x := by
    rw [Molecule.hamiltonian,Molecule.oneElectron,coulombEnergy_oneConfig]
    have hLap : Δ ζ (oneConfig x) = Δ η x := by
      change Δ (fun y => η (oneConfig.symm y)) (oneConfig x) = _
      rw [show oneConfig.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord.symm
        from LinearIsometryEquiv.piLpCongrLeft_symm oneCoord,laplacian_reindex oneCoord.symm hη.smooth]
      exact congrArg (Δ η) (oneConfig.symm_apply_apply x)
    rw [hLap,show ζ (oneConfig x)=η x by
      change η (oneConfig.symm (oneConfig x)) = η x
      rw [oneConfig.symm_apply_apply]]
    ring
  have h' : ∫ y, ((mol.hamiltonian ζ y-(L+1/2*slow.rate^2)*ζ y) •
      E.doubleTerm j J l l₀ X U y - ζ y • E.bidegreeSource j J l l₀ X U y)=0 := by
    convert h using 1
    apply integral_congr_ae
    filter_upwards with y
    simp only [bidegreeSource,smul_neg,sub_neg_eq_add]
  rw [← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding] at h'
  have h'' : ∫ y : R3, ((mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) •
      (E.doubleTerm j J l l₀ X U ∘ oneConfig) y - η y • (E.bidegreeSource j J l l₀ X U ∘ oneConfig) y)=0 := by
    simpa only [Function.comp_apply,he,ζ,oneConfig.symm_apply_apply] using h'
  have hη1 : MemLp (fun y=>mol.oneElectron η y-(L+1/2*slow.rate^2)*η y) 2 volume := by
    have hη2 : MemLp (mol.oneElectron η) 2 volume := by simpa using hη.memLp_oneElectron mol 0
    exact hη2.sub (hη.memLp.const_mul _)
  rw [integral_sub (L2Limit.integrable_smul hη1 ((E.doubleTerm_memLp j J l l₀ X U).comp_measurePreserving
    oneConfig.measurePreserving)) (L2Limit.integrable_smul hη.memLp (hf.comp_measurePreserving oneConfig.measurePreserving))] at h''
  exact sub_eq_zero.mp h''

end PairConeInitial
end MolecularGround
