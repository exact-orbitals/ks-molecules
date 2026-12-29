module

public import MolecularGround.Fractional.TrimerSymmetricHeat

/-! A one-sided transposition minorant forces a quantitative alternating gap.
No quotient or pointwise lower bound for a ground eigenfunction is used. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

def modulus (u : HeatSpace) : HeatSpace :=
  ((Lp.memLp u).norm.ofReal).toLp (fun x => (‖u x‖ : ℂ))

lemma modulus_ae (u : HeatSpace) : modulus u =ᵐ[volume] fun x => (‖u x‖ : ℂ) :=
  ((Lp.memLp u).norm.ofReal).coeFn_toLp

lemma modulus_norm (u : HeatSpace) : ‖modulus u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modulus_ae u] with x hx
  simp [hx]

lemma modulus_symmetric {mol : Molecule} {u : HeatSpace}
    (ha : ∀ p, (Motion.electrons mol p).pull u = Central.parity p • u) :
    SymmetricWave mol (modulus u) := by
  intro p
  let S := Motion.electrons mol p
  have hp : ‖Central.parity p‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [Central.parity,h]
  have he := S.pull_ae u
  rw [show S.pull u = _ from ha p] at he
  apply Lp.ext
  refine (S.pull_ae (modulus u)).trans ?_
  filter_upwards [S.mp.quasiMeasurePreserving.ae (modulus_ae u), modulus_ae u,
    he,Lp.coeFn_smul (Central.parity p) u] with x hx hy hz hw
  change modulus u (S.act x) = (‖u (S.act x)‖ : ℂ) at hx
  have hi : u (S.act x) = Central.parity p • u x := hz.symm.trans hw
  simp only [Function.comp_apply,hx,hi,hy,norm_smul,hp,one_mul]

def remainderWave (U : HeatSpace → HeatSpace) (q q' : HeatSpace) (β : ℝ)
    (u : HeatSpace) : HeatSpace := U u - ((β : ℂ) * ⟪q,u⟫_ℂ) • q'

def TransferMinorant (U : HeatSpace → HeatSpace) (q q' : HeatSpace) (β : ℝ) : Prop :=
  ∀ u : HeatSpace, ∀ᵐ x, ‖remainderWave U q q' β u x‖ ≤
    (remainderWave U q q' β (modulus u) x).re

lemma modulus_pair {u z w : HeatSpace} (h : ∀ᵐ x, ‖z x‖ ≤ (w x).re) :
    (⟪u,z⟫_ℂ).re ≤ (⟪modulus u,w⟫_ℂ).re := by
  rw [HeatResolvent.re_pair (F := u) (U := z) .rfl .rfl,
    HeatResolvent.re_pair (F := modulus u) (U := w) .rfl .rfl]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _) ?_
  filter_upwards [h,modulus_ae u] with x hx hu
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq ?_)
  rw [hu,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp [mul_comm]

lemma TransferMinorant.cost {mol : Molecule} {U : HeatSpace → HeatSpace}
    {u q : HeatSpace} {β : ℝ} (hb : 0 ≤ β)
    (ha : ∀ p, (Motion.electrons mol p).pull u = Central.parity p • u)
    (h : TransferMinorant U q ((Motion.electrons mol Motion.s).pull q) β) :
    β * ‖⟪q,u⟫_ℂ‖^2 ≤ (⟪modulus u,U (modulus u)⟫_ℂ).re - (⟪u,U u⟫_ℂ).re := by
  let S := Motion.electrons mol Motion.s
  have hm := modulus_pair (u := u) (h u)
  have he₁ : ⟪u,S.pull q⟫_ℂ = -⟪u,q⟫_ℂ := by
    have h₁ := S.pull.inner_map_map u q
    rw [show S.pull u = _ from ha Motion.s,Central.parity_s,neg_one_smul,inner_neg_left] at h₁
    exact neg_eq_iff_eq_neg.mp h₁
  have he₂ : ⟪modulus u,S.pull q⟫_ℂ = ⟪modulus u,q⟫_ℂ := by
    have h₂ := S.pull.inner_map_map (modulus u) q
    rw [show S.pull (modulus u) = _ from modulus_symmetric ha Motion.s] at h₂
    exact h₂
  have he (v : HeatSpace) : ((β : ℂ)*⟪q,v⟫_ℂ*⟪v,q⟫_ℂ).re = β * ‖⟪q,v⟫_ℂ‖^2 := by
    rw [mul_assoc,← inner_conj_symm v q,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.re_ofReal_mul,Complex.ofReal_re]
  unfold remainderWave at hm
  rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,he₁,he₂,
    mul_neg,Complex.sub_re,Complex.sub_re,Complex.neg_re,he,he] at hm
  linarith [mul_nonneg hb (sq_nonneg ‖⟪q,modulus u⟫_ℂ‖)]

namespace LocalizedGap.BlockLabels

variable {D : ℝ} {g : EquilateralTrimer D} {G : LocalizedGap} {H : HeatResolvent g.molecule}
  {hD : 384*G.R ≤ D} (P : G.BlockLabels g H hD)

theorem alternating_gap {q : HeatSpace} {β t : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t)
    (h : TransferMinorant (H.evolution (G.energy g H hD (some none)) t) q
      ((Motion.electrons g.molecule Motion.s).pull q) β) :
    β * ‖⟪q,(P.a : HeatSpace)⟫_ℂ‖^2 ≤
      t * (G.energy g H hD none - G.energy g H hD (some none)) := by
  let E := G.energy g H hD (some none)
  let U := H.evolution E t
  let k : HeatSpace := P.a
  let a := G.energy g H hD none - E
  have hn : ‖k‖ = 1 := P.an
  have hm := P.symmetric_contract (modulus_symmetric P.ap) ht
  have h1 : (⟪modulus k,U (modulus k)⟫_ℂ).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [modulus_norm,hn,one_mul]
    exact hm.trans_eq ((modulus_norm k).trans hn)
  have h2 : (⟪k,U k⟫_ℂ).re = Real.exp (-(t*a)) := by
    have hu : U k = Real.exp (-(t*a)) • k := P.heat_label none E ht
    rw [hu,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
      inner_self_eq_norm_sq_to_K,hn]
    simp only [RCLike.ofReal_one,one_pow,mul_one]
    exact Complex.ofReal_re _
  have hh : β * ‖⟪q,k⟫_ℂ‖^2 ≤ (⟪modulus k,U (modulus k)⟫_ℂ).re - (⟪k,U k⟫_ℂ).re :=
    h.cost hb P.ap
  change β * ‖⟪q,k⟫_ℂ‖^2 ≤ t * a
  linarith [Real.add_one_le_exp (-(t*a))]

end LocalizedGap.BlockLabels
end MolecularGround.Fractional.Trimer
