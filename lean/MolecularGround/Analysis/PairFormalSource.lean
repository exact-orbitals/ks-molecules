module
public import MolecularGround.Analysis.PairConeInitial
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial

variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- The common nonzero amplitude of the evaluation of the J-th formal term. -/
def amplitude (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ) (X : Config m) : ℝ :=
  let γ := tagExponent mol 2 D X
  Real.exp (-((l-Real.log ‖X‖)*γ))*‖X‖^((-(j:ℤ):ℝ)-γ)

/-- A fixed evaluation of the tag term, keeping the outer direction as a variable
for differentiation and its reference logarithmic shift fixed. -/
def termAt (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ) (X : Config m)
    (y : Config 2) : Config m  →  ℂ :=
  seriesTerm (tagExponent mol 2 D) (-(j:ℤ)) (fun l Y => (A.F j).value l Y y)
    (l-Real.log ‖X‖)

/-- The weak equation of a pair coefficient is a polynomial-multiplied sum of
lower-order values and their tag derivatives. -/
def sourceAt (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ) (X : Config m)
    (y : Config 2) : ℂ :=
  (- (A.amplitude j l X)⁻¹) •
    ∑ i ∈ Finset.range j, mol.tagOperator D (j-i) (pos y) (A.termAt i l X y) X

lemma amplitude_pos (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ)
    {X : Config m} (hX : X≠0) :
    0<A.amplitude j l X := by
  unfold amplitude
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (norm_pos_iff.2 hX) _)

lemma termAt_eval (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ) (X : Config m)
    (y : Config 2) :
    A.termAt j l X y X = A.amplitude j l X • (A.F j).value l X y := by
  simp [termAt,amplitude,seriesTerm]

/-- Every evaluated coefficient satisfies the lower-order forced pair
equation, once its explicitly defined source belongs to L². -/
theorem solvesWithSource_at (A : PairConeInitial mol D L C) (hC : IsDirectionCone C)
    (hm : 1 ≤ m) (j : ℕ) (l : ℝ) {X : Config m} (hX : X ∈ C)
    (hf : MemLp (A.sourceAt j l X) 2 volume) :
    SolvesWithSource mol L ((A.F j).value l X) (A.sourceAt j l X) := by
  obtain ⟨w,hw,hregular⟩ := (A.regular j).isWeightedH2
  obtain ⟨_,g,Δu,hu,_⟩ := (hregular l X).1
  refine ⟨⟨g,hu.hasH1Gradient⟩,hf.locallyIntegrable one_le_two,fun η hη => ?_⟩
  let c := A.amplitude j l X
  have hX0 : X≠0 := (hC.isOpenCone hm).ne_zero _ hX
  have hc : 0<c := A.amplitude_pos j l hX0
  have h := A.equation () j (l-Real.log ‖X‖) η hη X hX
  dsimp only at h
  simp only [Finset.sum_empty,sub_zero,Int.ofNat_zero,zero_sub] at h
  have hconv : ∫ y, ((mol.hamiltonian η y-L*η y) • A.termAt j l X y X +
      η y • ∑ i ∈ Finset.range j, mol.tagOperator D (j-i) (pos y) (A.termAt i l X y) X) =
      c • ∫ y, ((mol.hamiltonian η y-L*η y) • (A.F j).value l X y -
        η y • A.sourceAt j l X y) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [A.termAt_eval]
    change (mol.hamiltonian η y-L*η y) • (c • (A.F j).value l X y) +
      η y • (∑ i∈Finset.range j, mol.tagOperator D (j-i) (pos y) (A.termAt i l X y) X) =
      c • ((mol.hamiltonian η y-L*η y) • (A.F j).value l X y - η y •
        ((-c⁻¹) • ∑ i∈Finset.range j, mol.tagOperator D (j-i) (pos y) (A.termAt i l X y) X))
    simp only [smul_sub,smul_smul]
    have hcancel : c * (η y * -c⁻¹) = -η y := by field_simp
    rw [hcancel]
    module
  change ∫ y, ((mol.hamiltonian η y-L*η y) • A.termAt j l X y X +
      η y • ∑ i ∈ Finset.range j, mol.tagOperator D (j-i) (pos y) (A.termAt i l X y) X) = 0 at h
  rw [hconv,integral_sub (L2Limit.integrable_smul (memLp_hamiltonian hη) hu.hasH1Gradient.memLp)
    (L2Limit.integrable_smul hη.memLp hf)] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left hc.ne')

/-- Each evaluated coefficient is in `H²` and satisfies the equation almost everywhere. -/
theorem exists_h2_source_at (A : PairConeInitial mol D L C) (hC : IsDirectionCone C)
    (hm : 1 ≤ m) (j : ℕ) (l : ℝ) {X : Config m} (hX : X ∈ C)
    (hf : MemLp (A.sourceAt j l X) 2 volume) :
    ∃ g Δu, HasH2Laplacian ((A.F j).value l X) g Δu ∧
      mol.shifted L ((A.F j).value l X) Δu =ᵐ[volume] A.sourceAt j l X := by
  have h := A.solvesWithSource_at hC hm j l hX hf
  obtain ⟨g,hg⟩ := h.memH1
  have h2 := hg.hasH2Laplacian_of_shifted hf h.equation
  exact ⟨g,_,h2,ae_of_all _ fun y => shifted_of_equation (mol:=mol) (E:=L) (w:=((A.F j).value l X)) (A.sourceAt j l X) y⟩

end PairConeInitial
end MolecularGround
