module

public import MolecularGround.Fractional.TrimerIonGroundProjection

/-! Actual ionic energy error against the moving two-center product. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.PhysicalPair

open IonProductGap AtomicProfile

variable {D A K : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
  (T : AtomicTrial (D/8) K)

lemma vacancyPairing_bound (hd : 0 < D) (ht : Accurate T A) (a : Fin 2 ↪ Fin 3) :
    |P.ion.energy - referenceEnergy D 2| * |P.vacancyAmplitude T a| ≤
      √(residualConstant A 2)/D^2 := by
  let σ : Spins 2 := ![0,1]
  let u := P.ion.ψ σ
  let l := fun y => (2 * (g.molecule.coulombEnergy y - P.ion.energy)) • u y
  have hu : HasH2Laplacian u (P.ion.grad σ) l :=
    (P.ion.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      P.ion.equation P.hi.1.2.le P.hi.1.excess_eq_zero σ hη
  let E := referenceEnergy D 2
  obtain ⟨hm,hb⟩ := Accurate.product_residual g a ht hd (Or.inl rfl) a.injective
  let F : IonSpace := hm.toLp _
  have hh : ⟪F,P.ionMode⟫_ℝ = (P.ion.energy-E) * P.vacancyAmplitude T a := by
    have ham : P.vacancyAmplitude T a = ⟪movingWave g T a,P.ionMode⟫_ℝ := by
      rw [vacancyAmplitude,L2.inner_def (𝕜 := ℝ),← IonResolvent.re_pair (F := movingWave g T a) (U := P.ionMode) .rfl .rfl]
    rw [ham,← real_inner_smul_right,L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((integral_inner_shifted (mol := g.molecule) (L := E)
      (hu.const_smul (√2)) (siteProduct_test g T a).hasH2Laplacian_of_compact).trans ?_)
    · apply integral_congr_ae
      filter_upwards [P.ionMode_ae,hm.coeFn_toLp] with y hy hz
      rw [hy,show F y = _ from hz]
    · apply integral_congr_ae
      filter_upwards [P.ionMode_ae,Lp.coeFn_smul (P.ion.energy-E) P.ionMode,
        movingWave_ae g T a] with y hy hz hh
      rw [hz,Pi.smul_apply,hy,hh]
      congr 1
      simp only [Molecule.shifted,l,u,σ]
      module
  rw [← abs_mul,← hh]
  apply (abs_real_inner_le_norm F P.ionMode).trans
  rw [P.ionMode_norm,mul_one]
  unfold F
  apply le_of_sq_le_sq _ (by positivity)
  rw [Lp.norm_toLp,toReal_eLpNorm_sq hm,div_pow,← pow_mul]
  have hl : residualConstant A 2 ≤ (√(residualConstant A 2))^2 := by
    rcases le_total 0 (residualConstant A 2) with h|h
    · exact (sq_sqrt h).ge
    exact h.trans (sq_nonneg _)
  exact hb.trans (div_le_div_of_nonneg_right hl (by positivity))

theorem eventually_ionEnergy_error (A : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ {g : EquilateralTrimer D} (P : PhysicalPair g)
      {K : ℝ} (T : AtomicTrial (D/8) K), Accurate T A →
      |P.ion.energy - referenceEnergy D 2| ≤ 4*√(residualConstant A 2)/D^2 := by
  obtain ⟨C,hC,h⟩ := eventually_compactIon A
  filter_upwards [h,eventually_ge_atTop (2*C+1)] with D hh hd g P K T ht
  have hD : 0 < D := by linarith
  have he : ‖P.ionMode - P.compactIon T‖ ≤ 1/2 := by
    apply (hh P T ht).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm := P.compactIon_mass T hD
  have ha : ∃ a, 1/4 ≤ |P.vacancyAmplitude T a| := by
    by_contra! hn
    have hs : (∑ a, P.vacancyAmplitude T a^2) ≤ ∑ _a : Fin 2 ↪ Fin 3, (1/4:ℝ)^2 :=
      Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn a).le _
    norm_num [Fintype.card_embedding_eq,Nat.descFactorial] at hs
    nlinarith [norm_nonneg (P.ionMode - P.compactIon T)]
  obtain ⟨a,ha⟩ := ha
  rw [mul_div_assoc]
  linarith only [P.vacancyPairing_bound T hD ht a,mul_le_mul_of_nonneg_left ha
    (abs_nonneg (P.ion.energy-referenceEnergy D 2))]

end MolecularGround.Fractional.Trimer.PhysicalPair
