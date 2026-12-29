module

public import MolecularGround.Fractional.TrimerVacancyHamiltonian

/-! The quantitative residual of the exterior reference, with the true physical energies. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open AtomicProfile ReciprocalCrossing

variable {D K A : ℝ} (T : AtomicTrial (D/8) K) (g : EquilateralTrimer D)
  (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

def matchingCost (A : ℝ) := 6 * √(residualConstant A 2) + 4 * √errorMass + 1

lemma matchingCost_pos (A : ℝ) : 0 < matchingCost A := by unfold matchingCost; positivity

lemma radialError_bound {κ : ℝ} (hk : 1/2 ≤ κ) (x : R3) (hd : 0 < siteDistance g x)
    (i : Fin 3) : |radialError g κ x i| ≤ 1/siteDistance g x^2 := by
  have hκ : 0 < κ := by linarith
  have hh : κ⁻¹ ≤ (2:ℝ) := by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) hk
  have hp : |κ⁻¹-1| ≤ 1 := abs_le.mpr ⟨by linarith [inv_nonneg.mpr hκ.le], by linarith⟩
  have hr := siteDistance_le g x i
  have hr' := hd.trans_le hr
  rw [radialError,abs_div,abs_mul,sub_add_cancel,abs_of_pos (inv_pos.mpr hκ),
    abs_of_pos (by positivity : 0 < 2 * ‖x-g.position i‖ ^ 2)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 := mul_le_mul hp hh (inv_pos.mpr hκ).le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (siteDistance g x)),
    pow_le_pow_left₀ hd.le hr 2]

def siteError (P : PhysicalPair g) (x : R3) (i : Fin 3) (y : Config 2) :=
  ionicShift g P.ion.energy (T.vacancySpin g v i) y +
    vacancyPotential g x i y • T.vacancySpin g v i y -
    radialError g P.neutralRate x i • T.vacancySpin g v i y

include hv in
lemma siteError_bound (P : PhysicalPair g) (hk : 1/2 ≤ P.neutralRate)
    (hD : 0 < D) (ht : Accurate T A)
    (hE : |P.ion.energy-referenceEnergy D 2| ≤ 4*√(residualConstant A 2)/D^2)
    (x : R3) (hd : 0 < siteDistance g x) (i : Fin 3) :
    ∃ e : TaggedSpace 2, (e =ᵐ[volume] T.siteError g v P x i) ∧
      ‖e‖ ≤ matchingCost A * (1/siteDistance g x^2 + 1/D^2) := by
  obtain ⟨u,hu,hU⟩ := T.vacancyShift g v hv hD ht hE i
  have hr (j) : siteDistance g x ≤ dist x (g.position j) := by
    rw [dist_eq_norm_sub]; exact siteDistance_le g x j
  obtain ⟨w,hw,hW⟩ := T.vacancy_residual g v hv ht.2.1 x hd hr i
  let b := radialError g P.neutralRate x i
  let z := T.vacancyFiber g v hv i
  refine ⟨u+w-b • z,?_,?_⟩
  · filter_upwards [hu,hw,Lp.coeFn_sub (u+w) (b • z),Lp.coeFn_smul b z,
      Lp.coeFn_add u w,T.vacancyFiber_coe g v hv i] with y h₁ h₂ h₃ h₄ h₅ h₆
    change z y = _ at h₆
    change w y = _ • z y at h₂
    rw [h₃,Pi.sub_apply,h₄,Pi.smul_apply,h₅,Pi.add_apply,h₁,h₂,h₆]
    rfl
  have hz : ‖z‖ = 1 := (T.vacancyFiber_orthonormal g v hv (by linarith)).1 _
  apply (norm_sub_le _ _).trans
  rw [norm_smul,hz,mul_one,Real.norm_eq_abs]
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hU hW))
    (radialError_bound g hk x hd i)).trans
  unfold matchingCost
  have h₁ : 0 ≤ 6*√(residualConstant A 2)/siteDistance g x^2 := by positivity
  have h₂ : 0 ≤ 4*√errorMass/D^2 := by positivity
  have h₃ : 0 ≤ 1/D^2 := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

def matchingResidual (P : PhysicalPair g) (x : R3) (y : Config 2) :=
  -(1/2:ℝ) • (Δ (T.matchingVector g v hv P.neutralRate) x y) +
    (-(1/2:ℝ) • Δ (T.matchingProfile g v P.neutralRate x) y +
      (g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y - P.neutral.energy) •
        T.matchingProfile g v P.neutralRate x y)

lemma matchingResidual_eq (P : PhysicalPair g) (hk : 0 < P.neutralRate)
    (hE : P.neutralRate^2/2 = P.ion.energy-P.neutral.energy) (x : R3)
    (hd : 0 < siteDistance g x) :
    ∀ᵐ y, T.matchingResidual g v hv P x y = ∑ i, (shiftedSite g P.neutralRate x i / √π) •
      T.siteError g v P x i y := by
  let c := fun i => shiftedSite g P.neutralRate x i / √π
  let a := fun i => 2 * (P.neutralRate^2/2-1/dist x (g.position i)+radialError g P.neutralRate x i)
  let z i := T.vacancyFiber g v hv i
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • (a i • z i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (a i • z i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (a i) (z i)),
    ae_all_iff.mpr (T.vacancyFiber_coe g v hv)] with y hy h₁ h₂ h₃
  rw [matchingResidual,matchingVector_lap T g v hv hd hk,hy,Finset.sum_apply,
    matchingProfile_lap,matchingProfile,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : z i y = T.vacancySpin g v i y := h₃ i
  rw [h₁ i,Pi.smul_apply,h₂ i,Pi.smul_apply,hz,siteError,ionicShift,vacancyPotential]
  unfold c a
  rw [hE]
  module

theorem eventually_matchingResidual (A : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
      {K : ℝ} (T : AtomicTrial (D/8) K) (v : Fin 3 × Bool → SpinAmplitude)
      (hv : ∀ a, ‖v a‖ = 1), Accurate T A → ∀ x : R3, 0 < siteDistance g x →
      ∃ e : TaggedSpace 2, (e =ᵐ[volume] T.matchingResidual g v hv P x) ∧
        ‖e‖ ≤ matchingCost A * (1/siteDistance g x^2 + 1/D^2) * siteSum g P.neutralRate x := by
  filter_upwards [PhysicalPair.eventually_ionEnergy_error A,eventually_rates
    (ε := 1) (by norm_num),eventually_gt_atTop 0] with D he hk hD g P K T v hv ht x hd
  obtain ⟨hk₀,hkE,_⟩ := hk g P
  choose e he' hb using T.siteError_bound g v hv P hk₀ hD ht (he P T ht) x hd
  let w := shiftedSite g P.neutralRate x
  refine ⟨∑ i, (w i/√π) • e i,?_,?_⟩
  · filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (w i/√π) • e i),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i/√π) (e i)),ae_all_iff.mpr he',
      T.matchingResidual_eq g v hv P (by linarith) hkE x hd] with y hy hs hh hz
    rw [hy,Finset.sum_apply,hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i,Pi.smul_apply,hh i]
  rw [siteSum_eq_shifted,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hr : 0 < dist x (g.position i) := by rw [dist_eq_norm_sub]; exact hd.trans_le (siteDistance_le g x i)
  have hw : 0 ≤ w i := (radialSiteWeight_pos hr).le
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hw (sqrt_nonneg _)),mul_comm]
  have := matchingCost_pos A
  exact mul_le_mul (hb i) (div_le_self hw (one_le_sqrt.mpr (by linarith [pi_gt_three])))
    (by positivity) (by positivity)

end MolecularGround.Fractional.Trimer.AtomicTrial
