module

public import MolecularGround.Fractional.TrimerLevelBounds
public import MolecularGround.Fractional.TrimerTubeGeometry

/-! Uniform lower bound on the actual alternating splitting. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Tube

lemma bounded_split (u : HeatSpace) {M : ℝ} (hm : 0 < M)
    (hu : ∀ᵐ x, u x = ((u x).re : ℂ) ∧ ‖u x‖ ≤ M) (v : HeatSpace) :
    ∃ q : HeatSpace, BoundedProbe q ∧ (∀ᵐ x, q x ≠ 0 → u x ≠ 0) ∧
      ‖⟪u,v⟫_ℂ‖ ≤ 4*M*‖⟪q,v⟫_ℂ‖ := by
  let a := (2*M)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let p : HeatSpace := (a:ℂ) • (modulus u + u)
  let m : HeatSpace := (a:ℂ) • modulus u
  have h0 : ∀ᵐ x, p x = ((a*(‖u x‖+(u x).re) : ℝ) : ℂ) ∧ m x = ((a*‖u x‖ : ℝ) : ℂ) := by
    filter_upwards [hu,Lp.coeFn_smul (a:ℂ) (modulus u + u),Lp.coeFn_smul (a:ℂ) (modulus u),
      Lp.coeFn_add (modulus u) u,modulus_ae u] with x hx h1 h2 h3 h4
    unfold p m
    rw [h1,h2,Pi.smul_apply,Pi.smul_apply,h3,Pi.add_apply,h4,smul_eq_mul,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_add]
    exact ⟨congrArg (fun w => (a:ℂ)*((‖u x‖:ℂ)+w)) hx.1,rfl⟩
  have hp : BoundedProbe p ∧ (∀ᵐ x, p x ≠ 0 → u x ≠ 0) := by
    constructor
    · filter_upwards [h0,hu] with x hx hy
      rw [hx.1,Complex.ofReal_re]
      exact ⟨rfl,mul_nonneg ha.le (by linarith [(abs_le.mp (Complex.abs_re_le_norm (u x))).1]),
        (inv_mul_le_iff₀ (by positivity : 0 < 2*M)).mpr
          (by linarith [hy.2,Complex.re_le_norm (u x)])⟩
    filter_upwards [h0] with x hx hne h
    exact hne (by simp [hx.1,h])
  have hn : BoundedProbe m ∧ (∀ᵐ x, m x ≠ 0 → u x ≠ 0) := by
    constructor
    · filter_upwards [h0,hu] with x hx hy
      rw [hx.2,Complex.ofReal_re]
      exact ⟨rfl,mul_nonneg ha.le (norm_nonneg _),(inv_mul_le_iff₀ (by positivity : 0 < 2*M)).mpr
        (by linarith [hy.2])⟩
    filter_upwards [h0] with x hx hne h
    exact hne (by simp [hx.2,h])
  have he : p-m = (a:ℂ) • u := by unfold p m; rw [smul_add]; abel
  have h : ‖⟪u,v⟫_ℂ‖ ≤ 2*M*(‖⟪p,v⟫_ℂ‖+‖⟪m,v⟫_ℂ‖) := by
    have h1 := norm_sub_le ⟪p,v⟫_ℂ ⟪m,v⟫_ℂ
    rw [← inner_sub_left,he,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ha.le] at h1
    exact (inv_mul_le_iff₀ (by positivity : 0 < 2*M)).mp h1
  rcases le_total ‖⟪p,v⟫_ℂ‖ ‖⟪m,v⟫_ℂ‖ with h1|h1
  · exact ⟨m,hn.1,hn.2,by nlinarith⟩
  · exact ⟨p,hp.1,hp.2,by nlinarith⟩

namespace LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap)

lemma trial_region : ∀ᵐ y, (G.trialWave g 1) y ≠ 0 → ‖y - unswapped g‖ ≤ 2*G.R := by
  filter_upwards [G.trialWave_ae g 1] with y hy hne
  rw [hy] at hne
  have hh (i : Fin 3) : ‖pos (y-unswapped g) i‖ ≤ G.R := by
    rw [pos_sub,unswapped,pos_fromSites,← dist_eq_norm]
    exact (G.trial.product_support g (1:Labels) hne i).le
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith [G.radius])).mp
  rw [← sum_norm_pos_sq]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hh i) 2)).trans ?_
  simp
  nlinarith [sq_nonneg G.R]

lemma trial_bounded :
    ∃ M : ℝ, 0 < M ∧ ∀ {D : ℝ} (g : EquilateralTrimer D),
      ∀ᵐ x, (G.trialWave g 1) x = (((G.trialWave g 1) x).re : ℂ) ∧ ‖(G.trialWave g 1) x‖ ≤ M := by
  obtain ⟨C,hC⟩ := G.trial.test.compact.exists_bound_of_continuous G.trial.test.smooth.continuous
  let B := max C 1
  have hb : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨B^3,by positivity,fun {D} g => ?_⟩
  filter_upwards [G.trialWave_ae g 1] with x hx
  rw [hx,AtomicTrial.product,cellProbe]
  constructor
  · simp only [AtomicTrial.site,← Complex.ofReal_prod,Complex.ofReal_re]
  · rw [norm_prod]
    have he : B^3 = ∏ _i : Fin 3, B := by simp
    rw [he]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [AtomicTrial.site,Complex.norm_real]
    exact (hC _).trans (le_max_left _ _)

lemma pulled_probe (q : HeatSpace) (hq : BoundedProbe q)
    (hs : ∀ᵐ x, q x ≠ 0 → ‖x-unswapped g‖ ≤ 2*G.R) :
    BoundedProbe ((Motion.electrons g.molecule Motion.s).pull q) ∧
    ∀ᵐ x, (Motion.electrons g.molecule Motion.s).pull q x ≠ 0 →
      ‖x-permuteL (Equiv.swap 1 2) (unswapped g)‖ ≤ 2*G.R := by
  let S := Motion.electrons g.molecule Motion.s
  constructor
  · filter_upwards [S.pull_ae q,S.mp.quasiMeasurePreserving.ae hq] with x hx hy
    rw [hx]; exact hy
  · filter_upwards [S.pull_ae q,S.mp.quasiMeasurePreserving.ae hs] with x hx hy hn
    have h : ‖permuteL Motion.s x-unswapped g‖ ≤ 2*G.R := by
      apply hy
      exact fun h => hn (hx.trans h)
    rw [← (permuteL Motion.s).norm_map, map_sub] at h
    have he : permuteL Motion.s (permuteL Motion.s x) = x := by
      rw [permuteL_apply,permuteL_apply]
      ext ⟨i,k⟩
      change x (Motion.s (Motion.s i),k) = x (i,k)
      simp [Motion.s]
    rw [he] at h
    exact h

theorem eventually_alternating_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : HeatResolvent g.molecule)
      (hD : 384*G.R ≤ D), G.BlockLabels g H hD →
        c * Real.exp (-247/100*D) ≤ D * (G.energy g H hD none - G.energy g H hD (some none)) := by
  obtain ⟨M,hm,hh⟩ := G.trial_bounded
  have hg := Hydrogen.atomicGap_pos
  have hr := G.margin_pos
  have hc := mass_pos
  let b := Hydrogen.atomicGap/4 * (6*(4*M)^2)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨G.margin / b / mass,by positivity,?_⟩
  filter_upwards [eventually_transferPaths (2*G.R) (by linarith [G.radius]),
    eventually_level_lower,eventually_minorant,eventually_gt_atTop (0:ℝ)] with D ht hl hd hp g H hD P
  obtain ⟨q,hq,hq',hqn⟩ := bounded_split _ hm (hh g) P.a
  have hs : ∀ᵐ y, q y ≠ 0 → ‖y-unswapped g‖ ≤ 2*G.R := by
    filter_upwards [hq',G.trial_region g] with y hy hz
    exact fun hn => hz (hy hn)
  obtain ⟨hq₁,hs₁⟩ := G.pulled_probe g q hq hs
  have hmin := hd H _ (hl g G H hD P (some none)) (preserves_positive H _) _ _ hq hq₁
    (ht g _ _ hs hs₁)
  have ha := P.alternating_gap (rate_pos D).le (show 0 ≤ 4/5*D by positivity) hmin
  have hm' := P.line_overlap none (Or.inl rfl)
  rw [BlockLabels.vector] at hm'
  have he : G.margin / b ≤ ‖⟪q,(P.a : HeatSpace)⟫_ℂ‖^2 := by
    rw [div_le_iff₀ hb]
    have hi := pow_le_pow_left₀ (norm_nonneg _) hqn 2
    rw [mul_pow] at hi
    unfold b
    linarith only [hm',mul_le_mul_of_nonneg_left hi hg.le]
  have hf := (mul_le_mul_of_nonneg_left he (rate_pos D).le).trans ha
  have hz := mul_pos (rate_pos D) (div_pos hr hb)
  rw [show G.margin / b / mass * Real.exp (-247/100*D) = rate D * (G.margin/b) by
    unfold rate; ring]
  linarith

end LocalizedGap
end MolecularGround.Fractional.Trimer
