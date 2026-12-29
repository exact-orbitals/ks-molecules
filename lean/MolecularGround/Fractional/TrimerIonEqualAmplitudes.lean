module

public import MolecularGround.Fractional.TrimerIonGroundProjection

/-! The spatially cyclic ionic line and its signed normalized vacancy approximation. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

open AtomicProfile IonProductGap

variable {D A K : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
  (T : AtomicTrial (D/8) K)

def IonCyclic : Prop := ∀ᵐ y, P.ionMode (g.cycleConfig y) = P.ionMode y

private def turnSite : Fin 3 ↪ Fin 3 :=
  ⟨![1,2,0],by intro i j;fin_cases i <;> fin_cases j <;> decide⟩

private lemma mirrorEmbedding (g : EquilateralTrimer D) :
    MeasurableEmbedding (g.reflectConfig (n := 2)) := by
  let e : Config 2 ≃ᵐ Config 2 :=
    ⟨⟨_,_,g.reflectConfig_involutive,g.reflectConfig_involutive⟩,
      g.reflectConfig_mp.measurable,g.reflectConfig_mp.measurable⟩
  exact e.measurableEmbedding

private lemma amp_turn (hp : P.IonCyclic) (ht : Accurate T A) (a : Fin 2 ↪ Fin 3) :
    P.vacancyAmplitude T (a.trans turnSite) = P.vacancyAmplitude T a := by
  have hm := (g.otherMirror.reflectConfig_mp (n := 2)).comp g.reflectConfig_mp
  have he := (mirrorEmbedding g.otherMirror).comp (mirrorEmbedding g)
  have hi : ⟪movingWave g T (a.trans turnSite),P.ionMode⟫_ℂ =
      ⟪movingWave g T a,P.ionMode⟫_ℂ := by
    rw [inner_eq_integral_of_ae (movingWave_ae g T _) Filter.EventuallyEq.rfl,
      inner_eq_integral_of_ae (movingWave_ae g T _) Filter.EventuallyEq.rfl,
      ← (hm.comp hm).integral_comp (he.comp he)]
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    change ⟪T.ionProduct g _ (g.cycleConfig y),P.ionMode (g.cycleConfig y)⟫_ℂ = _
    rw [hy]
    congr 1
    change (∏ i, T.site (g.position ((a.trans turnSite) i)) (pos (g.cycleConfig y) i)) =
      ∏ i, T.site (g.position (a i)) (pos y i)
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg Complex.ofReal
    apply ht.1
    change ‖pos (g.cycleConfig y) i - g.position ((![1,2,0] : Fin 3 → Fin 3) (a i))‖ = _
    rw [g.pos_cycleConfig, ← g.siteCycle_position,← dist_eq_norm_sub]
    unfold EquilateralTrimer.siteCycle
    rw [g.otherMirror.reflect_dist,g.reflect_dist,g.otherMirror.reflect_dist,g.reflect_dist,dist_eq_norm_sub]
  exact congrArg Complex.re hi

private def seed : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩

private lemma amp_seed (hp : P.IonCyclic) (ht : Accurate T A) (a : Fin 2 ↪ Fin 3) :
    P.vacancyAmplitude T a = P.vacancyAmplitude T seed := by
  let b := seed.trans turnSite
  let c := b.trans turnSite
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hh : ∀ f : Fin 2 → Fin 3, f 0 ≠ f 1 →
      f = seed ∨ f = b ∨ f = c ∨ f = τ.toEmbedding.trans seed ∨
      f = τ.toEmbedding.trans b ∨ f = τ.toEmbedding.trans c := by
    unfold τ c b
    decide +kernel
  have hb := P.amp_turn T hp ht seed
  have hc := (P.amp_turn T hp ht b).trans hb
  rcases hh a (a.injective.ne (by decide)) with h|h|h|h|h|h <;>
    rw [DFunLike.coe_injective h]
  · exact hb
  · exact hc
  · exact P.vacancyAmplitude_reorder T seed τ
  · exact (P.vacancyAmplitude_reorder T b τ).trans hb
  · exact (P.vacancyAmplitude_reorder T c τ).trans hc

lemma vacancyAmplitude_eq (hp : P.IonCyclic) (ht : Accurate T A) (a b : Fin 2 ↪ Fin 3) :
    P.vacancyAmplitude T a = P.vacancyAmplitude T b :=
  (P.amp_seed T hp ht a).trans (P.amp_seed T hp ht b).symm

def vacancyUnit (g : EquilateralTrimer D) : IonSpace :=
  (1/√6 : ℝ) • ∑ a, movingWave g T a

lemma vacancyUnit_norm (hd : 0 < D) : ‖vacancyUnit T g‖ = 1 := by
  have he := (moving_orthonormal g T hd).inner_sum (fun _ => 1) (fun _ => 1) Finset.univ
  have hs : ‖∑ a, movingWave g T a‖^2 = 6 := by
    apply Complex.ofReal_injective
    push_cast
    simpa [inner_self_eq_norm_sq_to_K,Fintype.card_embedding_eq,Nat.descFactorial] using he
  rw [vacancyUnit,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← sqrt_sq (norm_nonneg (∑ a, movingWave g T a)),hs,one_div,inv_mul_cancel₀ (by positivity)]

lemma signed_vacancyUnit (hp : P.IonCyclic) (ht : Accurate T A) (hd : 0 < D) :
    ∃ s : ℝ, |s| = 1 ∧
      ‖P.ionMode-s • vacancyUnit T g‖ ≤ 2 * ‖P.ionMode-P.compactIon T‖ := by
  let r := P.vacancyAmplitude T seed * √6
  have he : P.compactIon T = r • vacancyUnit T g := by
    rw [compactIon,vacancyUnit,smul_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [P.amp_seed T hp ht,show r * (1/√6) = P.vacancyAmplitude T seed by
      unfold r;field_simp]
    rfl
  obtain ⟨s,hs,h⟩ : ∃ s : ℝ, |s| = 1 ∧ |r-s| = abs (1 - |r|) := by
    rcases le_total 0 r with hr|hr
    · exact ⟨1,abs_one,by rw [abs_of_nonneg hr,abs_sub_comm]⟩
    · exact ⟨-1,by simp,by rw [abs_of_nonpos hr,show r - -1 = 1 - -r by ring]⟩
  have hrev := abs_norm_sub_norm_le P.ionMode (P.compactIon T)
  rw [ionMode_norm,he,norm_smul,vacancyUnit_norm T hd,mul_one,Real.norm_eq_abs,← h] at hrev
  refine ⟨s,hs,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P.compactIon T) _).trans
  rw [two_mul]
  apply add_le_add le_rfl
  rw [he,← sub_smul,norm_smul,vacancyUnit_norm T hd,mul_one,Real.norm_eq_abs]
  exact hrev

theorem eventually_signed_vacancyUnit (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ {g : EquilateralTrimer D} (P : PhysicalPair g)
      {K : ℝ} (T : AtomicTrial (D/8) K), P.IonCyclic → Accurate T A →
      ∃ s : ℝ, |s| = 1 ∧ ‖P.ionMode-s • vacancyUnit T g‖ ≤ C/D^2 := by
  obtain ⟨C,hC,h⟩ := eventually_compactIon A
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with D hh hd g P K T hp ht
  obtain ⟨s,hs,he⟩ := P.signed_vacancyUnit T hp ht hd
  exact ⟨s,hs,he.trans ((mul_le_mul_of_nonneg_left (hh P T ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))⟩

end MolecularGround.Fractional.Trimer.PhysicalPair
