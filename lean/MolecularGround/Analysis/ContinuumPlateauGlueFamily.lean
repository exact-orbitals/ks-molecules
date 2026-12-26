module

public import MolecularGround.Analysis.ContinuumPlateauGluing

open Set Filter Metric MeasureTheory
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Simultaneous gluing of all overlapping local plateau holomorphic balls,
retaining the exact local values and hence their quantitative bounds. -/
theorem continuumPlateau_glue_family {ι : Type*} (x : ι → R3) (s : ι→ℝ)
    (u : R3→ℂ) (F : ι → ContinuumComplexR3 → ℂ)
    (ha : ∀ (i : ι), AnalyticOnNhd ℂ (F i) (ball (continuumRealEmbed (x i)) (s i)))
    (heq : ∀ (i : ι), ∀ᵐ (y : R3) ∂volume, y∈ball (x i) (s i) → u y=F i (continuumRealEmbed y)) :
    ∃ G : ContinuumComplexR3→ℂ,
      AnalyticOnNhd ℂ G (⋃ i, ball (continuumRealEmbed (x i)) (s i)) ∧
      ∀ (i : ι), EqOn G (F i) (ball (continuumRealEmbed (x i)) (s i)) := by
  classical
  let G : ContinuumComplexR3→ℂ := fun y =>
    if h : ∃ i, y∈ball (continuumRealEmbed (x i)) (s i) then F (Classical.choose h) y else 0
  have hG (i : ι) : EqOn G (F i) (ball (continuumRealEmbed (x i)) (s i)) := by
    intro y hy
    have hh : ∃ j, y∈ball (continuumRealEmbed (x j)) (s j) := ⟨i,hy⟩
    unfold G
    rw [dif_pos hh]
    exact continuumPlateau_overlap (x (Classical.choose hh)) (x i) (s (Classical.choose hh)) (s i)
      u (ha _) (ha _) (heq _) (heq _) ⟨Classical.choose_spec hh,hy⟩
  refine ⟨G,?_,hG⟩
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  have hEq : G =ᶠ[𝓝 y] F i := by
    filter_upwards [isOpen_ball.mem_nhds hi] with z hz
    exact hG i hz
  exact (ha i y hi).congr hEq.symm

end MolecularGround
