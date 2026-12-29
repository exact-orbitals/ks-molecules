module

public import MolecularGround.Fractional.TrimerCellIMS
public import MolecularGround.Fractional.TrimerSpectralMinMax

/-! Uniform localized-probe gap on the full scalar Sobolev space. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen

variable {R D K C : ℝ}

namespace AtomicTrial

variable (T : AtomicTrial R K) (g : EquilateralTrimer D)

lemma tendsto_projectionMass {f : Config 3 → ℂ} {u : ℕ → Config 3 → ℂ}
    (h : L2Limit Set.univ u f) :
    Tendsto (fun k => T.projectionMass g (u k)) atTop (𝓝 (T.projectionMass g f)) := by
  have ht : Tendsto (fun k => (h.memLp k).toLp (u k)) atTop (𝓝 (h.memLp_limit.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.memLp f h.memLp_limit).2 h.tendsto
  refine tendsto_finsetSum _ fun π _ => ?_
  have hp := T.product_mem g π
  have hi := (tendsto_const_nhds (x := hp.toLp _)).inner (𝕜 := ℂ) ht
  simpa only [fun k => inner_eq_integral_of_ae (𝕜 := ℂ) hp.coeFn_toLp (h.memLp k).coeFn_toLp,
    inner_eq_integral_of_ae (𝕜 := ℂ) hp.coeFn_toLp h.memLp_limit.coeFn_toLp] using hi.norm.pow 2

theorem h1_lower {L : ℝ} (hs : ∀ f, IsTest f → L * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + atomicGap/4 * T.projectionMass g f)
    {w : Config 3 → ℂ} {dw : Fin 3 × Fin 3 → Config 3 → ℂ} (hw : HasH1Gradient w dw) :
    L * (∫ x, ‖w x‖^2) ≤ energyForm g.molecule w dw + atomicGap/4 * T.projectionMass g w := by
  obtain ⟨u,hu,hL,hG⟩ := exists_smoothCompact_H1_l2Limit hw
  have hq := tendsto_coulombEnergyForm (mol := g.molecule)
    (fun k => (hu k).hasH1Gradient) hw hL hG
  exact le_of_tendsto_of_tendsto' (hL.tendsto_integral_sq.const_mul L)
    (hq.add ((T.tendsto_projectionMass g hL).const_mul _)) (fun k => hs _ (hu k))

/-- The smooth scalar gap for a specified compact atomic trial satisfying
the uniform localization bounds. -/
theorem uniform_smooth (hR : 13 ≤ R) (hK : 0 < K) (hC : 0 ≤ C)
    (h1 : 384*K ≤ R) (h2 : 96*C ≤ R) (h3 : 2/atomicGap ≤ R)
    (hcut : ∀ r : ℝ, 0 < r → ∀ z : R3, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x z ≤ r/2 → η x = 0) ∧ (∀ x, r ≤ dist x z → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ r⁻¹ ^ 2 * C)
    (hD : 384*R ≤ D) {f : Config 3 → ℂ} (hf : IsTest f) :
    (-3/2 + 1/(16*R)) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + atomicGap/4 * T.projectionMass g f := by
  have hr : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have hδ : 2/R ≤ atomicGap := by
    rw [div_le_iff₀ atomicGap_pos] at h3
    rw [div_le_iff₀ hr,mul_comm]
    exact h3
  have hK' : K/R^2 ≤ 1/(384*R) := by field_simp; linarith
  have hC' : R⁻¹ ^ 2 * C ≤ 1/(96*R) := by field_simp; linarith
  have hC'' : (2*R)⁻¹ ^ 2 * C ≤ 1/(96*R) := by field_simp; linarith
  have hD' : 1/D ≤ 1/(384*R) := one_div_le_one_div_of_le (by positivity) hD
  have hp : 0 < 1/R := by positivity
  have hcost : 4/D + 3*(R⁻¹ ^ 2 * C/2) ≤ 1/(16*R) := by
    simp only [div_eq_mul_inv,mul_inv_rev] at hC' hD' hp ⊢
    linarith
  have hshift := complex_shift (penalized_locallyIntegrable g R _) (real_penalized_shift
    atomic_lower hR (by linarith) (by positivity : 0 ≤ R⁻¹ ^ 2 * C)
    (fun i => hcut R hr (g.position i)) hcost)
  have hθ (j) := hcut (2*R) (by positivity) (g.position j)
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hθ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
    (T.smooth_lower g hf hr (by linarith) hK.le ?_ hshift (A := -3/2+1/(8*R)) ?_ ?_ ?_ hθ)
  all_goals
    simp only [div_eq_mul_inv,mul_inv_rev] at hC'' hK' hD' hδ hp ⊢
    linarith

end AtomicTrial

/-- The trial radius, orbitals and positive margin are all fixed before
the separation and orientation. No spectral existence assumption enters. -/
structure LocalizedGap where
  R : ℝ
  K : ℝ
  radius : 13 ≤ R
  positive : 0 < K
  small : 384*K ≤ R
  trial : AtomicTrial R K
  smooth : ∀ {D : ℝ} (g : EquilateralTrimer D), 384*R ≤ D →
    ∀ f, IsTest f → (-3/2 + 1/(16*R)) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + atomicGap/4 * trial.projectionMass g f

theorem exists_localizedGap (M : ℝ) : ∃ G : LocalizedGap, M ≤ G.R := by
  obtain ⟨K,hK,hT⟩ := compact_atomic_trials
  obtain ⟨C,hC,hcut⟩ := exists_angles
  obtain ⟨R,hM,hR,h1,h2,h3⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop (13:ℝ)).and
    ((eventually_ge_atTop (384*K)).and ((eventually_ge_atTop (96*C)).and
      (eventually_ge_atTop (2/atomicGap)))))).exists
  obtain ⟨u,hu,hv,hn,he⟩ := hT R (by linarith)
  let T : AtomicTrial R K := ⟨u,hu,hv,hn,he⟩
  exact ⟨⟨R,K,hR,hK,h1,T,fun g hD _ hf =>
    T.uniform_smooth g hR hK hC h1 h2 h3 hcut hD hf⟩,hM⟩

namespace LocalizedGap

variable (G : LocalizedGap) (g : EquilateralTrimer D)

def level := -3/2 + 1/(16*G.R)

lemma radius_pos : 0 < G.R := by linarith [G.radius]

lemma level_gt : -3/2 < G.level := by
  have := G.radius_pos
  exact lt_add_of_pos_right _ (by positivity)

theorem lower (hD : 384*G.R ≤ D) {f : Config 3 → ℂ}
    {df : Fin 3 × Fin 3 → Config 3 → ℂ} (hf : HasH1Gradient f df) :
    G.level * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df +
      atomicGap/4 * G.trial.projectionMass g f :=
  G.trial.h1_lower g (G.smooth g hD) hf

/-- The only six orthogonality conditions are to the compact products
indexed by the electron-to-site bijections. -/
theorem off_products (hD : 384*G.R ≤ D) {f : Config 3 → ℂ}
    {df : Fin 3 × Fin 3 → Config 3 → ℂ} (hf : HasH1Gradient f df)
    (ho : ∀ π : Equiv.Perm (Fin 3), (∫ x, ⟪G.trial.product g π x,f x⟫_ℂ) = 0) :
    G.level * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df := by
  simpa only [AtomicTrial.projectionMass,ho,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,add_zero] using G.lower g hD hf

open EquilateralTrimer

def index : Six ≃ Equiv.Perm (Fin 3) :=
  Fintype.equivOfCardEq (by simp [Six,Fintype.card_perm,Nat.factorial])

/-- Six actual strong eigenvectors are still required. Only the complementary
coercivity premise is discharged by the localization argument. -/
def spatialFloor (hD : 384*G.R ≤ D) (P : LowModes g.molecule G.level Six)
    (hsym : ∀ π, ∀ᵐ x, P.u (some none) (permute π x) = P.u (some none) x)
    (havg : ∀ i, ∀ᵐ x, P.u (some (some i)) x + P.u (some (some i)) (g.cycleConfig x) +
      P.u (some (some i)) (g.cycleConfig (g.cycleConfig x)) = 0) : g.SpatialFloor (P.A none) := by
  refine g.spatialFloorOfLocalized P hsym havg (fun i => G.trial.product g (index i))
    (fun i => G.trial.product_mem g _) ?_
  intro w dw hw ho
  exact G.off_products g hD hw (fun π => by simpa using ho (index.symm π))

end LocalizedGap

end MolecularGround.Fractional.Trimer
