module

public import MolecularGround.Fractional.TrimerCyclicIon

/-! The positive ionic mode has the canonical six-product approximation. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

open AtomicProfile IonProductGap

variable {D A K : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
  (T : AtomicTrial (D/8) K)

lemma vacancyAmplitude_nonneg (hn : ∀ᵐ y, 0 ≤ (P.ionMode y).re)
    (ht : Accurate T A) (a : Fin 2 ↪ Fin 3) : 0 ≤ P.vacancyAmplitude T a := by
  rw [vacancyAmplitude,L2.inner_def,← RCLike.re_eq_complex_re,← integral_re
    (L2.integrable_inner (𝕜 := ℂ) (movingWave g T a) P.ionMode)]
  apply integral_nonneg_of_ae
  filter_upwards [hn,(T.ionProduct_mem g a).coeFn_toLp] with y hy hh
  change movingWave g T a y = _ at hh
  rw [hh]
  simp [AtomicTrial.ionProduct,cellProbe,Fin.prod_univ_two,AtomicTrial.site,
    AtomicTrial.translate,RCLike.inner_apply]
  exact mul_nonneg hy (mul_nonneg (ht.2.1 _).1 (ht.2.1 _).1)

lemma positive_vacancyUnit (hp : P.IonCyclic) (hn : ∀ᵐ y, 0 ≤ (P.ionMode y).re)
    (ht : Accurate T A) (hd : 0 < D) :
    ‖P.ionMode-vacancyUnit T g‖ ≤ 2 * ‖P.ionMode-P.compactIon T‖ := by
  let b : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let r := P.vacancyAmplitude T b * √6
  have hr : 0 ≤ r := mul_nonneg (P.vacancyAmplitude_nonneg T hn ht b) (sqrt_nonneg _)
  have he : P.compactIon T = r • vacancyUnit T g := by
    rw [compactIon,vacancyUnit,smul_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [P.vacancyAmplitude_eq T hp ht a b,show r * (1/√6) = P.vacancyAmplitude T b by
      unfold r;field_simp]
    rfl
  have hrev := abs_norm_sub_norm_le P.ionMode (P.compactIon T)
  rw [ionMode_norm,he,norm_smul,vacancyUnit_norm T hd,mul_one,Real.norm_eq_abs,
    abs_of_nonneg hr,abs_sub_comm] at hrev
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P.compactIon T) _).trans
  rw [two_mul]
  apply add_le_add le_rfl
  rw [he,show r • vacancyUnit T g - vacancyUnit T g = (r-1) • vacancyUnit T g by rw [sub_smul,one_smul],norm_smul,vacancyUnit_norm T hd,mul_one,Real.norm_eq_abs]
  exact hrev

theorem eventually_positiveIon (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      ∃ P : PhysicalPair g, P.IonCyclic ∧ (∀ᵐ y, 0 ≤ (P.ionMode y).re) ∧
      ∀ {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      ‖P.ionMode-vacancyUnit T g‖ ≤ C/D^2 := by
  obtain ⟨C,hC,h⟩ := eventually_compactIon A
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_cyclicPair,h,eventually_gt_atTop 0] with D hp hh hd g
  obtain ⟨P,hp,hn⟩ := hp g
  refine ⟨P,hp,hn,fun {K} T ht => ?_⟩
  exact (P.positive_vacancyUnit T hp hn ht hd).trans
    ((mul_le_mul_of_nonneg_left (hh P T ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end MolecularGround.Fractional.Trimer.PhysicalPair
