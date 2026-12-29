module

public import MolecularGround.Fractional.TrimerBridgeRate
public import MolecularGround.Fractional.TrimerTaggedFiber
public import MolecularGround.Fractional.TrimerNearestBarrier

/-! From orthogonal vacancy fibers with shifted Coulomb rates to scalar
density comparison on the centered bridge window. -/

open MeasureTheory Filter Topology Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

variable {D : ℝ} (g : EquilateralTrimer D)

def shiftedSite (κ : ℝ) (x : R3) (i : Fin 3) :=
  radialSiteWeight κ (κ⁻¹-1) (dist x (g.position i))

def OrthogonalFiberComparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g,
      ∃ u : Fin 3 → TaggedSpace 2, Orthonormal ℝ u ∧ ∀ᵐ x, x ∈ middleWindow g →
        ‖taggedFiber P.neutral x - ∑ i, (shiftedSite g P.neutralRate x i / √π) • u i‖ ≤
          δ * ∑ i, shiftedSite g P.neutralRate x i ∧
        ‖taggedFiber P.ion x‖ ≤ C * ∑ i, shiftedSite g P.ionRate x i

private def eSite (x : R3) (i : Fin 3) := exp (-dist x (g.position i))

private lemma eSite_sq (x : R3) :
    ∑ i, eSite g x i ^ 2 = π * hydrogenSum g x := by
  rw [hydrogenSum,← mul_assoc,mul_inv_cancel₀ pi_pos.ne',one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eSite,sq,← exp_add]
  congr 1
  ring

private lemma eSite_sum (x : R3) :
    ∑ i, eSite g x i ≤ 4 * √(hydrogenSum g x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1 : ℝ)) (eSite g x)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,eSite_sq] at h
  norm_num at h
  have hp := hydrogenSum_pos g x
  nlinarith [sq_sqrt hp.le,sqrt_nonneg (hydrogenSum g x),mul_le_mul_of_nonneg_right pi_lt_four.le hp.le]

private lemma orthogonal_sum (x : R3) {u : Fin 3 → TaggedSpace 2} (hu : Orthonormal ℝ u) :
    ‖∑ i, (eSite g x i / √π) • u i‖ = √(hydrogenSum g x) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,hu.inner_sum]
  simp only [conj_trivial,← sq,div_pow,Real.sq_sqrt pi_pos.le,← Finset.sum_div,eSite_sq]
  rw [mul_div_cancel_left₀ _ pi_pos.ne']

private lemma relative_sq {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : 0 < δ) (hd' : δ ≤ 1/12) (h : |a - √b| ≤ 12*δ*√b) :
    |a^2/b-1| ≤ 36*δ := by
  have hp := sqrt_pos.mpr hb
  have hs : a + √b ≤ 3*√b := by
    nlinarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hd' hp.le]
  rw [div_sub_one hb.ne',abs_div,abs_of_pos hb,div_le_iff₀ hb,
    show a^2-b = (a-√b)*(a+√b) by nlinarith [sq_sqrt hb.le],abs_mul,abs_of_pos (by positivity : 0 < a+√b)]
  refine (mul_le_mul h hs (by positivity) (by positivity)).trans_eq ?_
  calc
    _ = 36*δ*(√b)^2 := by ring
    _ = _ := by rw [sq_sqrt hb.le]

private lemma neutral_bound (x : R3) (u : Fin 3 → TaggedSpace 2) (hu : Orthonormal ℝ u)
    (v : TaggedSpace 2) (w : Fin 3 → ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/12)
    (hw : ∀ i, |w i - eSite g x i| ≤ δ * eSite g x i)
    (hv : ‖v - ∑ i, (w i / √π) • u i‖ ≤ δ * ∑ i, w i) :
    |‖v‖^2 / hydrogenSum g x - 1| ≤ 36*δ := by
  have h₁ : ∑ i, w i ≤ 2 * ∑ i, eSite g x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp : 0 < eSite g x i := exp_pos _
    nlinarith [(abs_le.mp (hw i)).2]
  have h₂ : ‖(∑ i, (w i / √π) • u i) - ∑ i, (eSite g x i / √π) • u i‖ ≤
      δ * ∑ i, eSite g x i := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_smul,norm_smul,hu.norm_eq_one,mul_one,Real.norm_eq_abs,← sub_div,
      abs_div,abs_of_pos (sqrt_pos.mpr pi_pos)]
    exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by linarith [pi_gt_three]))).trans (hw i)
  apply relative_sq (norm_nonneg _) (hydrogenSum_pos g x) hd hd'
  rw [← orthogonal_sum g x hu]
  refine (abs_norm_sub_norm_le _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hv.trans (mul_le_mul_of_nonneg_left h₁ hd.le)) h₂).trans ?_))
  rw [orthogonal_sum g x hu]
  linarith [mul_le_mul_of_nonneg_left (eSite_sum g x) hd.le]

theorem OrthogonalFiberComparison.centered (h : OrthogonalFiberComparison) :
    CenteredBridgeComparison := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(C*4)^2,sq_nonneg _,fun ε hε => ?_⟩
  let δ := min (1/12) (ε/36)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 4,h δ hd,eventually_shifted_weights hd]
    with D hD h₀ hs g hg P
  obtain ⟨u,hu,hf⟩ := h₀ g hg P
  filter_upwards [hf,taggedFiber_norm P.neutral,taggedFiber_norm P.ion] with x h₁ hn hi hx
  have hw (i : Fin 3) := hs g P _ (window_dist hD hg hx i).1 (window_dist hD hg hx i).2
  rw [← hn,← hi]
  constructor
  · exact (neutral_bound g x u hu _ _ hd (min_le_left _ _) (fun i => (hw i).1)
      (h₁ hx).1).trans (by linarith [show δ ≤ ε/36 from min_le_right _ _])
  · have hb : ∑ i, shiftedSite g P.ionRate x i ≤ ∑ i, eSite g x i :=
      Finset.sum_le_sum fun i _ => (hw i).2
    have he := (h₁ hx).2.trans (mul_le_mul_of_nonneg_left (hb.trans (eSite_sum g x)) hC)
    rw [← mul_assoc] at he
    have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
    rwa [mul_pow,sq_sqrt (hydrogenSum_pos g x).le] at hh

end MolecularGround.Fractional.Trimer
