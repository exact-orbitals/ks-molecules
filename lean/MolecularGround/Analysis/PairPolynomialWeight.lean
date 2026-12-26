module
public import MolecularGround.Analysis.PairExteriorWeight
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace ExteriorWeight

/-- A polynomial in the two lengths costs only an arbitrarily small part of
each marginal exponential weight. -/
lemma polynomial_two_lengths_le_exp (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C>0, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      (1+r+s)^p ≤ C*Real.exp (ε*(r+s)) := by
  let δ := ε/(p+1:ℕ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : (p:ℝ)*δ≤ε := by
    dsimp [δ]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<((p+1:ℕ):ℝ))]
    push_cast
    nlinarith
  refine ⟨(1+δ⁻¹)^p,by positivity,fun r s hr hs=>?_⟩
  let x := r+s
  have hx : 0≤x := add_nonneg hr hs
  have he : 1≤Real.exp (δ*x) := Real.one_le_exp (mul_nonneg hδ.le hx)
  have hlin : x≤δ⁻¹*Real.exp (δ*x) := by
    have h := Real.add_one_le_exp (δ*x)
    have h' := mul_le_mul_of_nonneg_left (show δ*x≤Real.exp (δ*x) by linarith) (inv_nonneg.2 hδ.le)
    rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul] at h'
    exact h'
  have hbase : 1+x≤(1+δ⁻¹)*Real.exp (δ*x) := by
    rw [add_mul,one_mul]
    exact add_le_add he hlin
  have hpow := pow_le_pow_left₀ (show 0≤1+x by positivity) hbase p
  rw [mul_pow,← Real.exp_nat_mul] at hpow
  rw [show 1+r+s=1+x by dsimp [x]; ring]
  refine hpow.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hδε hx)) (by positivity)


lemma memLp_jointWeight_polynomial_mul {u J : Config 2 → ℂ} {t b ε : ℝ}
    (hε : 0 < ε) (hu : MemLp u 2 volume) (hJ : AEStronglyMeasurable J volume)
    {C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (hpoly : ∀ x, ‖J x‖ ≤ C*(1+‖pos x 0‖+‖pos x 1‖)^p)
    (h : MemLp (fun x => jointWeight (t+ε) (b+ε) x • u x) 2 volume) :
    MemLp (fun x => jointWeight t b x • (J x*u x)) 2 volume := by
  obtain ⟨B,hB,hP⟩ := polynomial_two_lengths_le_exp p hε
  have hC' : 0 ≤ C*B := by positivity
  have hw : Continuous (jointWeight t b) :=
    Real.continuous_exp.comp (((continuous_pos (0:Fin 2)).norm.const_mul t).add
      ((continuous_pos (1:Fin 2)).norm.const_mul b))
  refine (h.const_smul (C*B)).mono (hw.aestronglyMeasurable.smul
    (hJ.mul hu.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  have hJ' : ‖J x‖≤(C*B)*Real.exp (ε*(‖pos x 0‖+‖pos x 1‖)) :=
    (hpoly x).trans ((mul_le_mul_of_nonneg_left
      (hP _ _ (norm_nonneg _) (norm_nonneg _)) hC).trans_eq (by ring))
  simp only [Pi.smul_apply,norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg hC',
    abs_of_pos (jointWeight_pos _ _ _)]
  have he : jointWeight t b x * Real.exp (ε*(‖pos x 0‖+‖pos x 1‖)) =
      jointWeight (t+ε) (b+ε) x := by
    rw [jointWeight,jointWeight,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ jointWeight t b x * ((C*B)*Real.exp (ε*(‖pos x 0‖+‖pos x 1‖))*‖u x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ' (norm_nonneg _))
        (jointWeight_pos _ _ _).le
    _ = (C*B) * ((jointWeight t b x * Real.exp (ε*(‖pos x 0‖+‖pos x 1‖))) * ‖u x‖) := by ring
    _ = _ := by rw [he,abs_of_nonneg hC,abs_of_pos hB]

end ExteriorWeight
end MolecularGround
