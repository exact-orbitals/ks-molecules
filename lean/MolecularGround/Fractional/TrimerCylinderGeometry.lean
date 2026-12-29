module

public import MolecularGround.Fractional.TrimerCenteredTrialUpper

/-! The pair cylinders have different farthest sites and lie within the comparison window. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

theorem pair_axis_normal :
    ⟪pairMid g - g.position 0,g.mirrorUnitNormal⟫_ℝ = 0 := by
  let a := pairMid g - g.position 0
  let b := g.mirrorAxis
  have he : ‖a + (1/2:ℝ) • b‖ ^ 2 = ‖a - (1/2:ℝ) • b‖ ^ 2 := by
    rw [show a+(1/2:ℝ) • b = g.position 2 - g.position 0 by
          unfold a b pairMid EquilateralTrimer.mirrorAxis; module,
        show a-(1/2:ℝ) • b = g.position 1 - g.position 0 by
          unfold a b pairMid EquilateralTrimer.mirrorAxis; module,
        ← dist_eq_norm,← dist_eq_norm,g.equilateral 2 0 (by decide),g.equilateral 1 0 (by decide)]
  rw [norm_add_sq_real,norm_sub_sq_real a ((1/2:ℝ) • b),real_inner_smul_right] at he
  have hu : ⟪a,b⟫_ℝ = 0 := by linarith
  rw [EquilateralTrimer.mirrorUnitNormal,real_inner_smul_right,hu,mul_zero]

theorem pair_axis_separation (hd : 0 < D) (l : ℝ) {u : DiskPlane}
    (h : 8000*‖u‖^2 ≤ D) : 4*D/5 < dist (pairChart g (u,l)) (g.position 0) := by
  let y := pairMid g + l • g.mirrorUnitNormal
  have hy : dist y (g.position 0)^2 = 3/4 * D^2+l^2 := by
    rw [dist_eq_norm,show y - g.position 0 = pairMid g - g.position 0 + l • g.mirrorUnitNormal by
      unfold y;abel,norm_add_sq_real,real_inner_smul_right,pair_axis_normal,
      ← dist_eq_norm,dist_comm,pairMid_zero,norm_smul,g.norm_mirrorUnitNormal,Real.norm_eq_abs]
    simp [sq_abs]
  have hx : dist (pairChart g (u,l)) y ^ 2 = D * ‖u‖^2 := by
    rw [dist_eq_norm,pairChart,g.normalChart_apply]
    dsimp only [y,pairMid]
    rw [show ∀ a b c : R3, a + b + c - (c+b) = a by intros;abel]
    change ‖pairIso g (√D • u)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hd.le]
  have h₁ : 17*D/20 < dist y (g.position 0) := by
    nlinarith [dist_nonneg (x := y) (y := g.position 0)]
  have h₂ : dist (pairChart g (u,l)) y ≤ D/20 := by
    nlinarith [mul_le_mul_of_nonneg_left h hd.le]
  linarith [dist_triangle y (pairChart g (u,l)) (g.position 0),dist_comm y (pairChart g (u,l))]

def cylinderCell (i : Fin 3) :=
  {x | ∀ j, j ≠ i → dist x (g.position j) < dist x (g.position i)}

theorem measurable_cylinderCell (i : Fin 3) : MeasurableSet (cylinderCell g i) := by
  unfold cylinderCell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

theorem disjoint_cylinderCell {i j : Fin 3} (h : i ≠ j) :
    Disjoint (cylinderCell g i) (cylinderCell g j) :=
  Set.disjoint_left.mpr fun _ hx hy => (hx j h.symm).not_ge (hy i h).le

theorem cylinder_chart_bounds (hd : 0 < D) {u : DiskPlane} (h : 8000*‖u‖^2 ≤ D)
    {l : ℝ} (hl : l ∈ Ioc (-D/4) (D/4)) :
    dist (pairChart g (u,l)) (g.position 1) ∈ Icc (D/4) (4*D/5) ∧
    dist (pairChart g (u,l)) (g.position 2) ∈ Icc (D/4) (4*D/5) := by
  have aux {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc (D/4) (3*D/4))
      (he : r^2 = s^2+D*‖u‖^2) : r ∈ Icc (D/4) (4*D/5) := by
    obtain ⟨ha,hb⟩ := hs
    exact ⟨by nlinarith [mul_nonneg hd.le (sq_nonneg ‖u‖)],
      by nlinarith [mul_le_mul_of_nonneg_left h hd.le]⟩
  obtain ⟨ha,hb⟩ := hl
  exact ⟨aux dist_nonneg ⟨by dsimp;linarith,by dsimp;linarith⟩ (pair_dist_one g hd.le (u,l)),
    aux dist_nonneg ⟨by dsimp;linarith,by dsimp;linarith⟩ (pair_dist_two g hd.le (u,l))⟩

theorem cylinder_chart_mem (hd : 0 < D) (hg : ∀ i, ‖g.position i‖ ≤ D)
    (G : EquilateralTrimer D) (e : Equiv.Perm (Fin 3)) (he : G.position = g.position ∘ e)
    {u : DiskPlane} (h : 8000*‖u‖^2 ≤ D) {l : ℝ} (hl : l ∈ Ioc (-D/4) (D/4)) :
    pairChart G (u,l) ∈ middleWindow g ∩ cylinderCell g (e 0) := by
  let x := pairChart G (u,l)
  have h₀ : 4*D/5 < dist x (G.position 0) := pair_axis_separation G hd l h
  obtain ⟨h₁,h₂⟩ := cylinder_chart_bounds G hd h hl
  have hv (i) : g.position (e i) = G.position i := by rw [he];rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hn := norm_le_norm_sub_add x (G.position 1)
    rw [← dist_eq_norm] at hn
    have h' := hg (e 1)
    rw [hv] at h'
    change ‖x‖ ≤ _
    linarith [show dist x (G.position 1) ≤ _ from h₁.2]
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [hv]
    fin_cases i
    · change _ ≤ dist x (G.position 0);linarith
    · exact h₁.1
    · exact h₂.1
  intro j hj
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [hv,hv]
  fin_cases j
  · exact (hj rfl).elim
  · exact h₁.2.trans_lt h₀
  · exact h₂.2.trans_lt h₀

end MolecularGround.Fractional.Trimer
