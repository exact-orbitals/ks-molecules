module

public import MolecularGround.Fractional.TrimerCycleExpansion
public import MolecularGround.Fractional.TrimerTrivialLevel
public import MolecularGround.Fractional.TrimerExchangeLower
public import MolecularGround.Fractional.TrimerTwoTimeAlgebra
public import MolecularGround.Fractional.TrimerLowSectorBounds

/-! Strict ordering of the two nontrivial labelled three-electron levels
and existence of a real mirror-even neutral ground state. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

namespace LocalizedGap

open BlockLabels

variable (G : LocalizedGap)

lemma eventually_base_shift {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      ((-3/2-ε : ℝ) : EReal) ≤ groundEnergy g.molecule 3 := by
  obtain ⟨D₀,h₀,h⟩ := low_sector_lower (ε := 1) one_pos
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop (4/ε)] with D hd hD g
  have hp := h₀.trans_le hd
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h D hd g).2
  have he : 4/D ≤ ε := (div_le_iff₀ hp).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hD)
  simp only [div_eq_mul_inv] at he ⊢
  linarith

theorem eventually_entry {M : ℝ} (hM : 0 < M) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : HeatResolvent g.molecule)
      (hD : 384*G.R ≤ D), G.BlockLabels g H hD →
      ∀ t : ℝ, 0 ≤ t → t ≤ 2*M*D →
      |entry (g := g) (H := H) (hD := hD) t| ≤ Real.exp (-5/2*D) := by
  let ε := 1/(16*M)
  have hε : 0 < ε := by unfold ε; positivity
  let C := 12+21*M
  filter_upwards [eventually_base_shift hε,G.eventually_trivial_upper hε,
    eventually_physical_heat_entry M,eventually_ge_atTop (G.R^2),eventually_ge_atTop ((4*C)^2)]
    with D hb hu hh hr hC g H hD P t ht ht'
  let L := -3/2-ε
  let E := G.energy g H hD (some none)
  let u := G.trialWave g 1
  let v := G.trialWave g Motion.c
  have hp : 0 < D := by linarith [G.radius]
  have hs : G.R ≤ 2*√D := by
    have h : G.R ≤ √D := (Real.le_sqrt G.radius_pos.le hp.le).mpr hr
    linarith [G.radius]
  have he : |(⟪v,H.evolution L t u⟫_ℂ).re| ≤ Real.exp (-3*D+C*√D) := by
    rw [HeatResolvent.re_pair (F := v) (U := H.evolution L t u)
      (G.trialWave_ae g Motion.c) .rfl]
    exact hh g H L t (hb g) ht ht' (G.trial.product g (1:Labels)) (G.trial.product_mem g _)
      (G.trial.product_norm g _) (fun x hx i => (G.trial.product_support g (1:Labels) hx i).le.trans hs)
      Motion.c (by decide +kernel) _ (G.trial.product_mem g Motion.c)
      (G.trial.product_norm g _) (fun x hx i => (G.trial.product_support g Motion.c hx i).le.trans hs)
  change |(⟪v,H.evolution E t u⟫_ℂ).re| ≤ _
  rw [H.evolution_shift E u L t,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right]
  change |((↑(Real.exp (-(t*(L-E)))):ℂ) * ⟪v,H.evolution L t u⟫_ℂ).re| ≤ _
  rw [Complex.re_ofReal_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hc : 4*C ≤ √D := (Real.le_sqrt (by unfold C; positivity) hp.le).mpr hC
  have hu' : E ≤ -3/2+ε := hu g H hD P
  have h1 : -(t*(L-E)) ≤ D/4 := by
    have h2 : (2*M*D)*(2*ε) = D/4 := by unfold ε; field_simp; ring
    unfold L
    linarith [mul_le_mul_of_nonneg_left hu' ht,mul_le_mul_of_nonneg_right ht' hε.le]
  linarith [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg D),Real.sq_sqrt hp.le]

theorem eventually_strict_order (hR : G.Radial) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : HeatResolvent g.molecule)
      (hD : 384*G.R ≤ D), G.BlockLabels g H hD →
      G.energy g H hD (some (some 0)) < G.energy g H hD none := by
  obtain ⟨c,hc,hgap⟩ := G.eventually_alternating_lower
  let A₀ := G.margin/(6*(Hydrogen.atomicGap/4))
  have hg := G.margin_pos
  have hh := Hydrogen.atomicGap_pos
  have hA₀ : 0 < A₀ := by unfold A₀; positivity
  let M := 3/G.margin
  have hM : 0 < M := by unfold M; positivity
  have hm : M*G.margin = 3 := div_mul_cancel₀ _ hg.ne'
  have hm1 : 1 ≤ M := by
    unfold M margin
    rw [le_div_iff₀ (by have := G.radius_pos; positivity)]
    rw [one_mul,div_le_iff₀ (by have := G.radius_pos; positivity)]
    linarith [G.radius]
  filter_upwards [hgap,G.eventually_entry hM,eventually_gt_atTop (0:ℝ),
    eventually_two_time_strict_gap c A₀ 2 hc hA₀ (by norm_num)]
    with D hlow he hD₀ hstrict g H hD P
  let a := alternatingGap (g := g) (H := H) (hD := hD)
  let b := standardGap (g := g) (H := H) (hD := hD)
  let A := P.amplitude (some none)
  let C := P.amplitude none
  let B := P.standard
  let t := M*D
  have ht : D ≤ t := le_mul_of_one_le_left hD₀.le hm1
  have ht₀ : 0 < t := hD₀.trans_le ht
  have hA : A₀ ≤ A := by
    unfold A A₀
    rw [P.amplitude_line hR _ (Or.inr rfl),div_le_iff₀ (by positivity)]
    unfold mode
    linarith [P.line_overlap _ (Or.inr rfl)]
  have hC : 0 ≤ C := by
    unfold C
    rw [P.amplitude_line hR _ (Or.inl rfl)]
    exact sq_nonneg _
  have hu (s : ℝ) (hs : t ≤ s) (hs' : s ≤ 2*t) :
      |A + C*Real.exp (-s*a) + B*Real.exp (-s*b)| ≤ 2*Real.exp (-5/2*D) := by
    have h1 := ht₀.le.trans hs
    have h2 := he g H hD P s h1 (by rw [mul_assoc]; exact hs')
    have h3 : Real.exp (-(s*G.margin)) ≤ Real.exp (-5/2*D) := by
      rw [Real.exp_le_exp]
      have h4 : t*G.margin = 3*D := by unfold t; rw [mul_right_comm,hm]
      linarith [mul_le_mul_of_nonneg_right hs hg.le]
    rw [two_mul]
    exact (P.expansion_error h1).trans (add_le_add h2 h3)
  have hfirst := hu t le_rfl (by linarith)
  have hsecond := hu (2*t) (by linarith) le_rfl
  have hdouble (z : ℝ) : Real.exp (-(2*t)*z) = Real.exp (-t*z)^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [hdouble,hdouble] at hsecond
  have hba : b < a := hstrict hA hC ht (hlow g H hD P) le_rfl hfirst hsecond
  exact (sub_lt_sub_iff_right (G.energy g H hD (some none))).mp hba

end LocalizedGap

/-- A real, mirror-even, spin-projection one-half neutral ground state
exists at every sufficiently large separation. -/
theorem eventually_neutral_member :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      ∃ s : State g.molecule 3, g.IsNeutralMember s := by
  obtain ⟨G,_,hr⟩ := exists_radialGap 0
  filter_upwards [G.eventually_strict_order hr,eventually_ge_atTop (384*G.R)] with D h hD g
  obtain ⟨H⟩ := exists_heatResolvent g.molecule
  obtain ⟨P⟩ := G.block_labels g H hD hr
  obtain ⟨s,hs⟩ := g.exists_neutral_ground
  apply g.exists_neutralMember_of_cycle hs
  intro hc
  obtain ⟨F⟩ := P.floor
  obtain ⟨u,du,hu,ho,hn,he⟩ := P.odd_trial
  have h₁ := F.cycle_lower s hs.1 hc
  have h₂ := g.ground_le_of_odd_trial (B := G.energy g H hD (some (some 0))) hu ho
    (by rw [hn]; exact zero_lt_one) (by rw [he,hn,mul_one])
  have h₃ : s.energy ≤ G.energy g H hD (some (some 0)) :=
    EReal.coe_le_coe_iff.mp (hs.2.trans_le h₂)
  exact (h g H hD P).not_ge (h₁.trans h₃)

end MolecularGround.Fractional.Trimer
