module
public import MolecularGround.Analysis.PairPhysicalPhase
open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

/-- Positive homogeneous solution of the projected characteristic
equation. Here j is the first nonvanishing outer index. -/
def pairPhysicalFactor {m : ℕ} (D d : ℝ) (j i : ℕ)
    (a : Config m × Config 1) (t : ℝ) : ℝ :=
  t^i * Real.exp (-((i+j:ℕ):ℝ)*Real.log (1-D*t/d)) * pairPhysicalPhase D d a t

lemma pairPhysicalFactor_pos {m : ℕ} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (j i : ℕ) (a : Config m × Config 1) {t : ℝ} (ht : 0<t)
    (ht' : t<d/D) : 0<pairPhysicalFactor D d j i a t := by
  have hu : 0<1-D*t/d := by
    rw [sub_pos,div_lt_iff₀ hd,one_mul]
    have h := (lt_div_iff₀ hD).1 ht'
    linarith
  unfold pairPhysicalFactor pairPhysicalPhase
  exact mul_pos (mul_pos (pow_pos ht _) (Real.exp_pos _))
    (mul_pos (pairPhaseRegularUnit_pos D d a t) (Real.exp_pos _))

/-- Exact integrating-factor identity for Eq. (6), with no approximate
normalization or division by a spectral projection. -/
theorem pairPhysicalFactor_hasDerivAt {m : ℕ} {D d l r : ℝ}
    (hD : 0<D) (hd : 0<d) (h0 : (0:ℝ)∈Set.Ioo l r) (hT : d/D∈Set.Ioo l r)
    (a : Config m × Config 1)
    (hTube : ∀ s∈Set.Ioo l r,(a,s)∈pairCrossNormalizedDomain m)
    (j i : ℕ) {t : ℝ} (ht : 0<t) (ht' : t<d/D) :
    let Q := pairCrossCoulomb (pairUnit a.1) (pairUnit a.2)
    HasDerivAt (pairPhysicalFactor D d j i a)
      (-(t*(Q t-Q 0)-D*t*j-d*i)/((d-D*t)*t)*pairPhysicalFactor D d j i a t) t := by
  have hu : 0<1-D*t/d := by
    rw [sub_pos,div_lt_iff₀ hd,one_mul]
    have h := (lt_div_iff₀ hD).1 ht'
    linarith
  have hg : d-D*t≠0 := by
    have h := (lt_div_iff₀ hD).1 ht'
    linarith
  have hf : HasDerivAt (fun s : ℝ=>1-D*s/d) (-D/d) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul D).div_const d) using 1
    · rfl
    · ring
  have hpow := (hasDerivAt_id t).pow i
  have hz := ((pairPhase_logDerivative hD hd ht').const_mul (-((i+j:ℕ):ℝ))).exp
  have hq := pairPhysicalPhase_hasDerivAt hD hd h0 hT a hTube ht ht'
  have hp := (hpow.mul hz).mul hq
  have htn : t≠0 := ht.ne'
  have h1 : t^(i-1)*(i:ℝ)=t^i*(i:ℝ)/t := by
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.succ_sub_one,pow_succ]
      field_simp
  convert hp using 1
  · rfl
  · simp only [pairPhysicalFactor, id_eq, Pi.mul_apply, Pi.pow_apply, Nat.cast_add,mul_one]
    rw [show (i:ℝ)*t^(i-1)=t^i*(i:ℝ)/t by rw [mul_comm]; exact h1]
    rw [show d/D-t=(d-D*t)/D by field_simp <;> ring]
    field_simp [htn,hu.ne',hg,hd.ne',hD.ne',show d/D-t≠0 from sub_ne_zero.2 ht'.ne']
    <;> ring_nf
    <;> field_simp [show -(t*D)+d≠0 by simpa [mul_comm,sub_eq_add_neg,add_comm] using hg]
    <;> ring

end MolecularGround
