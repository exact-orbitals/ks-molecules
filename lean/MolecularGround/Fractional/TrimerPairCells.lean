module

public import MolecularGround.Fractional.TrimerPairChart

/-! The three physical nearest-pair cells cover the intermediate region.
Ties need not be removed in the upper bound. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

def pairLabels (i : Fin 3) : EquilateralTrimer D where
  position := g.position ∘ Equiv.swap 0 i
  injective := g.injective.comp (Equiv.swap 0 i).injective
  equilateral := fun _ _ h => g.equilateral _ _ ((Equiv.swap 0 i).injective.ne h)

lemma pairLabels_zero (i : Fin 3) : (pairLabels g i).position 0 = g.position i := by
  simp [pairLabels]

def activeCell (i : Fin 3) :=
  bridgeRegion g ∩ {x : R3 | ∀ j, dist x (g.position j) ≤ dist x (g.position i)}

lemma activeCell_measurable (i : Fin 3) : MeasurableSet (activeCell g i) := by
  refine MeasurableSet.inter (MeasurableSet.inter ?_ (farRegion_measurable g).compl) ?_
  · exact (MeasurableSet.iUnion fun _ => measurableSet_closedBall).compl
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)

lemma activeCell_cover {x : R3} (h : x ∈ bridgeRegion g) : ∃ i, x ∈ activeCell g i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => dist x (g.position j))
    Finset.univ_nonempty
  exact ⟨i,h,fun j => hi j (Finset.mem_univ _)⟩

def chartAt (i : Fin 3) := pairChart (pairLabels g i)

def chartCost (ρ : R3 → ℝ) (i : Fin 3) (z : BridgePlane) :=
  2 * exp D * (activeCell g i).indicator (fun y => ρ y * trialSpeed g y) (chartAt g i z)

lemma chartCost_measurable (hD : 0 < D) {ρ : R3 → ℝ} (hi : Integrable ρ) (i : Fin 3) :
    AEStronglyMeasurable (chartCost g ρ i) volume :=
  aestronglyMeasurable_const.mul
    (((trialSpeed_integrable g hi).indicator (activeCell_measurable g i)).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving (pairChart_quasi _ hD))

theorem chartCost_integral (hD : 0 < D) {ρ : R3 → ℝ} (hi : Integrable ρ) (i : Fin 3) :
    (∫ y in activeCell g i, ρ y * trialSpeed g y) = bridgeScale D * ∫ z, chartCost g ρ i z := by
  unfold chartCost chartAt bridgeScale
  rw [integral_const_mul,integral_pairChart _ hD ((trialSpeed_integrable g hi).indicator
    (activeCell_measurable g i)),integral_indicator (activeCell_measurable g i),exp_neg]
  field_simp

theorem bridge_chart_cover (hD : 0 < D) {ρ : R3 → ℝ} (hi : Integrable ρ) (hp : ∀ x, 0 ≤ ρ x) :
    (∫ y in bridgeRegion g, ρ y * trialSpeed g y) ≤
      bridgeScale D * ∑ i, ∫ z, chartCost g ρ i z := by
  let f := fun y => ρ y * trialSpeed g y
  have hf : Integrable f := trialSpeed_integrable g hi
  have hB : MeasurableSet (bridgeRegion g) := MeasurableSet.inter
    (MeasurableSet.iUnion fun _ => measurableSet_closedBall).compl (farRegion_measurable g).compl
  have hA (i) := hf.indicator (activeCell_measurable g i)
  rw [Finset.mul_sum,← integral_indicator hB]
  simp_rw [← chartCost_integral g hD hi,← integral_indicator (activeCell_measurable g _)]
  rw [← integral_finsetSum _ (fun i _ => hA i)]
  refine integral_mono (hf.indicator hB) (integrable_finsetSum _ (fun i _ => hA i)) fun x => ?_
  have h0 (i) : 0 ≤ (activeCell g i).indicator f x :=
    Set.indicator_nonneg (fun y _ => mul_nonneg (hp y) (by unfold trialSpeed;positivity)) _
  by_cases hx : x ∈ bridgeRegion g
  · obtain ⟨i,hi'⟩ := activeCell_cover g hx
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hi']
  rw [Set.indicator_of_notMem hx]
  exact Finset.sum_nonneg fun i _ => h0 i

def BridgeDensityBound (ρ : R3 → ℝ) (C : ℝ) : Prop :=
  ∀ᵐ x, x ∈ bridgeRegion g → ∀ i, (∀ j, dist x (g.position i) ≤ dist x (g.position j)) →
    ρ x ≤ C * exp (-2*dist x (g.position i))

lemma activeCell_distances (hD : 0 < D) (i : Fin 3) (z : BridgePlane)
    (h : chartAt g i z ∈ activeCell g i) :
    let x := chartAt g i z
    ∃ (a : Fin 3) (r : ℝ), 0 ≤ r ∧ r^2 = (D/2+|z.2|)^2 + D*‖z.1‖^2 ∧
      (∀ j, j ≠ a → r ≤ dist x (g.position j)) ∧
      ∀ j, dist x (g.position a) ≤ dist x (g.position j) := by
  intro x
  let p := Equiv.swap (0 : Fin 3) i
  let d (j : Fin 3) := dist x (g.position (p j))
  have hf (j) : d j ≤ d 0 := by
    unfold d
    rw [show p 0 = i by simp [p]]
    exact h.2 _
  have h1 : d 1 ^ 2 = (D/2+z.2)^2 + D*‖z.1‖^2 := pair_dist_one (pairLabels g i) hD.le z
  have h2 : d 2 ^ 2 = (D/2-z.2)^2 + D*‖z.1‖^2 := pair_dist_two (pairLabels g i) hD.le z
  have hd (j) : 0 ≤ d j := dist_nonneg
  rcases le_total 0 z.2 with hz|hz
  · have hm : d 2 ≤ d 1 := by nlinarith [hd 2,hd 1]
    refine ⟨p 2,d 1,hd _,by rw [abs_of_nonneg hz];exact h1,?_,?_⟩
    · intro j
      obtain ⟨k,rfl⟩ := p.surjective j
      change p k ≠ p 2 → d 1 ≤ d k
      fin_cases k
      · exact fun _ => hf 1
      · exact fun _ => le_rfl
      exact fun e => (e rfl).elim
    intro j
    obtain ⟨k,rfl⟩ := p.surjective j
    change d 2 ≤ d k
    fin_cases k
    · exact hf 2
    · exact hm
    exact le_rfl
  have hm : d 1 ≤ d 2 := by nlinarith [hd 2,hd 1]
  refine ⟨p 1,d 2,hd _,by rw [abs_of_nonpos hz,← sub_eq_add_neg];exact h2,?_,?_⟩
  · intro j
    obtain ⟨k,rfl⟩ := p.surjective j
    change p k ≠ p 1 → d 2 ≤ d k
    fin_cases k
    · exact fun _ => hf 2
    · exact fun e => (e rfl).elim
    exact fun _ => le_rfl
  intro j
  obtain ⟨k,rfl⟩ := p.surjective j
  change d 1 ≤ d k
  fin_cases k
  · exact hf 1
  · exact le_rfl
  exact hm

theorem chartCost_bound (hD : 0 < D) {ρ : R3 → ℝ} {C : ℝ}
    (hρ : BridgeDensityBound g ρ C) (i : Fin 3) :
    ∀ᵐ z, BridgeCellBound g ρ C z (chartCost g ρ i z) := by
  filter_upwards [(pairChart_quasi (pairLabels g i) hD).ae hρ] with z hz
  by_cases h : chartAt g i z ∈ activeCell g i
  · obtain ⟨a,r,hr,he,hj,ha⟩ := activeCell_distances g hD i z h
    exact Or.inr ⟨_,a,r,h.1,hr,he,hj,hz h.1 a ha,by rw [chartCost,Set.indicator_of_mem h]⟩
  exact Or.inl (by rw [chartCost,Set.indicator_of_notMem h,mul_zero])

end MolecularGround.Fractional.Trimer
