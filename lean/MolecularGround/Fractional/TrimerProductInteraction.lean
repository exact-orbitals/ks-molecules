module

public import MolecularGround.Fractional.TrimerAtomicMonopole
public import MolecularGround.Fractional.TrimerCellGap
public import MolecularGround.Analysis.FarResidual

/-! The static interaction about −3/D on separated products with two or
three occupied sites. -/

open MeasureTheory Filter Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

namespace AtomicProfile

variable {D R K M : ℝ} {n : ℕ} (g : EquilateralTrimer D)

lemma reciprocal_diff {a : ℝ} (hd : 0 < D) (hm : M ≤ D/2) (ha : |a-D| ≤ M) :
    |1/a-1/D| ≤ 2*M/D^2 := by
  have hp : D/2 ≤ a := by linarith [(abs_le.mp ha).1]
  have ha₀ : 0 < a := by linarith
  rw [show 1/a-1/D = (D-a)/(a*D) by field_simp,abs_div,abs_of_pos (by positivity : 0 < a*D),
    abs_sub_comm]
  refine (div_le_div_of_nonneg_right ha (by positivity)).trans ?_
  have hm₀ := (abs_nonneg _).trans ha
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hp hm₀]

lemma attraction_diff (hd : 0 < D) (hm : M ≤ D/2) (y : R3) (i : Fin 3)
    (hy : dist y (g.position i) ≤ M) :
    |g.molecule.potential y - (1/dist y (g.position i) + 2/D)| ≤ 4*M/D^2 := by
  have hh (j : Fin 2) :
      |1/dist y (g.position (i.succAbove j)) - 1/D| ≤ 2*M/D^2 := by
    refine reciprocal_diff hd hm ?_
    have h := abs_dist_sub_le y (g.position i) (g.position (i.succAbove j))
    rw [g.equilateral _ _ (Fin.succAbove_ne i j).symm] at h
    exact h.trans hy
  have he : g.molecule.potential y = ∑ k, 1/dist y (g.position k) := rfl
  rw [he,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two]
  convert (abs_add_le _ _).trans (add_le_add (hh 0) (hh 1)) using 2 <;> ring

def staticDefect (a : Fin n → Fin 3) (y : Config n) :=
  g.molecule.coulombEnergy y + (∑ j, 1/dist (pos y j) (g.position (a j))) + 3/D

lemma staticDefect_bound (hd : 0 < D) (hm : M ≤ D/4)
    (hn : n = 2 ∨ n = 3) (a : Fin n → Fin 3) (ha : Function.Injective a)
    (y : Config n) (hy : ∀ j, dist (pos y j) (g.position (a j)) ≤ M) :
    |staticDefect g a y| ≤ 48*M/D^2 := by
  let U := fun j => g.molecule.potential (pos y j) -
    (1/dist (pos y j) (g.position (a j)) + 2/D)
  let V := fun j k => if j < k then 1/dist (pos y j) (pos y k) - 1/D else 0
  have hu (j) : |U j| ≤ 4*M/D^2 := attraction_diff g hd (by linarith) _ _ (hy j)
  have hm₀ : 0 ≤ M := by
    obtain ⟨j⟩ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    exact dist_nonneg.trans (hy j)
  have hv (j k) : |V j k| ≤ 4*M/D^2 := by
    unfold V
    split
    · rename_i hj
      rw [show 4*M = 2*(2*M) by ring]
      apply reciprocal_diff hd (by linarith)
      have hh := abs_dist_sub_le (pos y j) (g.position (a j)) (pos y k)
      have hk := abs_dist_sub_le (pos y k) (g.position (a k)) (g.position (a j))
      rw [dist_comm (pos y k) (g.position (a j)),g.equilateral _ _ (ha.ne hj.ne.symm)] at hk
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hk).1,
        (abs_le.mp hk).2,hy j,hy k]
    simp only [abs_zero];positivity
  have he : staticDefect g a y = -(∑ j, U j) + ∑ j, ∑ k, V j k := by
    rcases hn with rfl|rfl <;>
      norm_num [staticDefect,Molecule.coulombEnergy,U,V,Fin.sum_univ_two,Fin.sum_univ_three] <;> ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun j _ => hu j)
    (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => hv j k))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases hn with rfl|rfl <;> norm_num <;> field_simp <;> linarith

variable (T : AtomicTrial R K) (hu : ∀ x, 0 ≤ T.u x ∧ T.u x ≤ exp (-‖x‖))
    (hd : 0 < D) (hR : R ≤ D/4)
    (hn : n = 2 ∨ n = 3) (a : Fin n → Fin 3) (ha : Function.Injective a)

def siteProduct := cellProbe (fun i => T.site (g.position (a i)))

include hu hd hR hn ha in
lemma staticProductBound (y : Config n) :
    ‖staticDefect g a y • siteProduct g T a y‖ ^ 2 ≤
      (96/D^2)^2 * ∏ i, exp (-‖pos y i - g.position (a i)‖) := by
  by_cases hz : siteProduct g T a y = 0
  · rw [hz,smul_zero,norm_zero,zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
  let s := fun i => ‖pos y i - g.position (a i)‖
  let b := fun i => T.u (pos y i - g.position (a i))
  have hs (i) : s i < R := by
    by_contra! h
    apply hz
    unfold siteProduct cellProbe
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [AtomicTrial.site,AtomicTrial.translate,T.vanish _ h]
  have hpos (i) : 0 ≤ s i := norm_nonneg _
  have hb (i) : 0 ≤ b i ∧ b i ≤ exp (-s i) := hu _
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have h := staticDefect_bound g hd ((hs j).le.trans hR) hn a ha y
    (fun i => by rw [dist_eq_norm];exact hm i (Finset.mem_univ _))
  have ht : ‖siteProduct g T a y‖ = ∏ i, b i := by
    unfold siteProduct cellProbe
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ‖(b i : ℂ)‖ = b i
    rw [Complex.norm_real,Real.norm_of_nonneg (hb i).1]
  let f := fun i => exp (-(s i / 2))
  have hi : s j * (∏ i, b i) ≤ 2 * ∏ i, f i := by
    rw [← Finset.mul_prod_erase _ b hj,← Finset.mul_prod_erase _ f hj,
      ← mul_assoc,← mul_assoc]
    refine mul_le_mul ((mul_le_mul_of_nonneg_left (hb j).2 (hpos j)).trans
      (radial_moments (hpos j)).1) ?_ (Finset.prod_nonneg fun i _ => (hb i).1)
        (mul_nonneg (by norm_num) (exp_pos _).le)
    refine Finset.prod_le_prod₀ (fun i _ => (hb i).1) fun i _ =>
      (hb i).2.trans (exp_le_exp.mpr (by linarith [hpos i]))
  rw [norm_smul,Real.norm_eq_abs,ht]
  have hl : |staticDefect g a y| * (∏ i, b i) ≤ 96/D^2 * ∏ i, f i := by
    refine (mul_le_mul_of_nonneg_right h (Finset.prod_nonneg fun i _ => (hb i).1)).trans ?_
    convert mul_le_mul_of_nonneg_left hi (show 0 ≤ 48/D^2 by positivity) using 1 <;> ring
  refine (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => (hb i).1)) hl 2).trans_eq ?_
  rw [mul_pow,← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change exp (-(s i/2))^2 = exp (-s i)
  rw [sq,← exp_add];congr 1;ring

lemma measurable_staticDefect : Measurable (staticDefect g a) := by
  have hh (j : Fin n) : Measurable fun y : Config n => pos y j := (continuous_pos j).measurable
  unfold staticDefect
  exact ((measurable_coulombEnergy _).add (Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.div ((hh i).dist measurable_const))).add measurable_const

include hu hd hR hn ha in
theorem static_residual :
    MemLp (fun y => staticDefect g a y • siteProduct g T a y) 2 volume ∧
    (∫ y, ‖staticDefect g a y • siteProduct g T a y‖^2) ≤ (96/D^2)^2 * (8*π)^n := by
  let f (i : Fin n) (w : R3) := exp (-‖w - g.position (a i)‖)
  have he := hydrogen_mass (k := 1) (by norm_num)
  norm_num at he
  have hi (i : Fin n) : Integrable (f i) := by
    simpa only [f,Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-g.position (a i))).integrable_comp_of_integrable he.1
  have hm : AEStronglyMeasurable (fun y => staticDefect g a y • siteProduct g T a y) volume :=
    (measurable_staticDefect g a).aestronglyMeasurable.smul
      (cellProbe_mem (b := fun i => T.site (g.position (a i))) (fun i => T.site_mem _)).aestronglyMeasurable
  have h := (integrable_pos_prod hi).const_mul ((96/D^2)^2)
  have hle := staticProductBound g T hu hd hR hn a ha
  have ht := h.mono_nonneg (hm.norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hle)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ht,(integral_mono ht h hle).trans_eq ?_⟩
  have hf (i) : (∫ y, f i y) = 8*π :=
    (integral_sub_right_eq_self (fun y => exp (-‖y‖)) (g.position (a i))).trans he.2
  rw [integral_const_mul,integral_pos_prod]
  simp [hf]

end AtomicProfile

end MolecularGround.Fractional.Trimer
