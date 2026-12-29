module

public import MolecularGround.Fractional.TrimerPositiveIon
public import MolecularGround.Fractional.TrimerNeutralOrderedTrial
public import MolecularGround.Fractional.TrimerSignedTaggedTrace

/-! Contraction of the ordered even spin trial with the same positive ion. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer Trimer.AtomicTrial Trimer.PhysicalPair Trimer.IonProductGap Trimer.AtomicProfile

variable {D A K : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
  (T : AtomicTrial (D/8) K)

private def occ (a : Fin 3 × Bool) : Fin 2 ↪ Fin 3 :=
  ⟨occupiedSites a,fun i j h => Fin.succ_injective _ ((siteOrder_bijective a).1
    (show siteOrder a i.succ = siteOrder a j.succ by simpa [siteOrder] using h))⟩

private theorem spinSign (i : Fin 3) :
    evenAssignmentSign (i,false) (upJoined ![0,1]) -
    evenAssignmentSign (i,false) (upJoined ![1,0]) -
    (evenAssignmentSign (i,true) (upJoined ![0,1]) -
    evenAssignmentSign (i,true) (upJoined ![1,0])) = if i = 0 then -4 else 2 := by
  let e (a : Fin 3 × Bool) : Equiv.Perm (Fin 3) := Equiv.swap 0 a.1 *
    (if decide (a.1 = 2) = a.2 then 1 else Equiv.swap 1 2)
  have hh : ∀ a : Fin 3 × Bool, ∀ j, siteOrder a j = e a j := by
    unfold e;decide +kernel
  have he (a) : orderedAssignment a = e a := Equiv.ext (hh a)
  simp only [evenAssignmentSign,he]
  unfold e
  fin_cases i <;> decide +kernel

private lemma spinTerm (a : Fin 3 × Bool) (σ : Spins 2) :
    ⟪(ionicReal_mem P.ion σ).toLp (ionicReal P.ion σ),
      (upCoord σ).compLpL 2 volume (T.orderedFiber g evenAssignmentAmplitude
        evenAssignmentAmplitude_norm a)⟫_ℝ =
      (singletAmplitude σ * (evenAssignmentSign a (upJoined σ) : ℝ) / √2) *
        P.vacancyAmplitude T (occ a) := by
  rw [L2.inner_def,vacancyAmplitude,L2.inner_def,← RCLike.re_eq_complex_re,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (movingWave g T (occ a)) P.ionMode),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(ionicReal_mem P.ion σ).coeFn_toLp,
    (upCoord σ).coeFn_compLpL (T.orderedFiber g evenAssignmentAmplitude
      evenAssignmentAmplitude_norm a),
    (T.orderedSpin_mem g evenAssignmentAmplitude evenAssignmentAmplitude_norm a).coeFn_toLp,
    (T.ionProduct_mem g (occupiedSites a)).coeFn_toLp,P.ionMode_reconstruct σ,
    P.ionMode_real] with y h₁ h₂ h₃ h₄ h₅ h₆
  change movingWave g T (occ a) y = _ at h₄
  rw [h₁,h₂,orderedFiber,h₃,h₄,real_inner_eq_re_inner ℂ]
  change RCLike.re ⟪ionicReal P.ion σ y,T.ionProduct g (occupiedSites a) y *
    ((evenAssignmentSign a (upJoined σ) : ℂ) / (√2 : ℝ))⟫_ℂ = _
  simp [ionicReal,h₅,Complex.real_smul,RCLike.inner_apply,div_eq_mul_inv,h₆]
  rw [show (√2)⁻¹ = √2 / 2 by field_simp; norm_num]
  ring

private lemma orderedContract (a : Fin 3 × Bool) :
    sameIonTaggedProjection P.ion (T.orderedFiber g evenAssignmentAmplitude
      evenAssignmentAmplitude_norm a) =
      ((evenAssignmentSign a (upJoined ![0,1]) : ℝ) -
        (evenAssignmentSign a (upJoined ![1,0]) : ℝ)) / 2 * P.vacancyAmplitude T (occ a) := by
  unfold sameIonTaggedProjection
  simp only [sum_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,spinTerm P T]
  have hu : (Finset.univ : Finset (Spins 2)) = {![0,0], ![0,1], ![1,0], ![1,1]} := by decide
  rw [hu,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [singletAmplitude]
  simp [show (![0,0] : Spins 2) ≠ ![0,1] by decide,show (![0,0] : Spins 2) ≠ ![1,0] by decide,
    show (![1,0] : Spins 2) ≠ ![0,1] by decide,show (![1,1] : Spins 2) ≠ ![0,1] by decide,
    show (![1,1] : Spins 2) ≠ ![1,0] by decide]
  field_simp
  ring_nf
  norm_num

theorem sameIonTaggedProjection_even (hp : P.IonCyclic) (ht : Accurate T A)
    (b : Fin 2 ↪ Fin 3) (i : Fin 3) :
    sameIonTaggedProjection P.ion (T.vacancyFiber g evenAssignmentAmplitude
      evenAssignmentAmplitude_norm i) =
      -(√2 * P.vacancyAmplitude T b) * (if i = 0 then 1 else -(1/2)) := by
  rw [vacancyFiber,map_smul,map_sub,orderedContract,orderedContract,
    P.vacancyAmplitude_eq T hp ht _ b,P.vacancyAmplitude_eq T hp ht (occ (i,true)) b,
    smul_eq_mul,← sub_mul,← sub_div]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (spinSign i)
  push_cast at h
  rw [h]
  split <;> field_simp <;> norm_num

theorem eventually_even_contraction (A : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ {g : EquilateralTrimer D} (P : PhysicalPair g)
      {K : ℝ} (T : AtomicTrial (D/8) K), P.IonCyclic → (∀ᵐ y, 0 ≤ (P.ionMode y).re) →
      Accurate T A → ∃ a : ℝ, 1/2 ≤ a ∧ a ≤ 1 ∧ ∀ i : Fin 3,
        sameIonTaggedProjection P.ion (T.vacancyFiber g evenAssignmentAmplitude
          evenAssignmentAmplitude_norm i) =
          -a * (if i = 0 then 1 else -(1/2)) := by
  obtain ⟨C,hC,h⟩ := eventually_compactIon A
  filter_upwards [h,eventually_ge_atTop (2*C+1)] with D hh hd g P K T hp hn ht
  have hD : 0 < D := by linarith
  have he : ‖P.ionMode - P.compactIon T‖ ≤ 1/2 := by
    apply (hh P T ht).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let b : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  have hm := P.compactIon_mass T hD
  have hs : (∑ a, P.vacancyAmplitude T a^2) = 6 * P.vacancyAmplitude T b^2 := by
    simp_rw [fun a => P.vacancyAmplitude_eq T hp ht a b]
    simp [Fintype.card_embedding_eq,Nat.descFactorial]
  rw [hs] at hm
  have hr : (√2 * P.vacancyAmplitude T b)^2 = 2 * P.vacancyAmplitude T b^2 := by
    rw [mul_pow,sq_sqrt (by norm_num)]
  have ha : 0 ≤ √2 * P.vacancyAmplitude T b :=
    mul_nonneg (sqrt_nonneg _) (P.vacancyAmplitude_nonneg T hn ht b)
  refine ⟨_,?_,?_,sameIonTaggedProjection_even P T hp ht b⟩
  · nlinarith [norm_nonneg (P.ionMode - P.compactIon T)]
  · nlinarith [sq_nonneg ‖P.ionMode - P.compactIon T‖]

end MolecularGround.Fractional.ReciprocalCrossing
