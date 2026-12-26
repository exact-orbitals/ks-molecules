module
public import MolecularGround.Analysis.PairCrossSeries
public import Mathlib.Analysis.Calculus.DSlope
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- After removal of the sole characteristic pole, the phase integrand is
analytic through the characteristic endpoint. -/
def pairPhaseRegular {m : ℕ} (X : Config m) (U : Config 1) (D d t : ℝ) : ℝ :=
  -(dslope (pairCrossCoulomb X U) (d/D) t)/D

/-- The pole coefficient is exactly the phase residue already tied to the
physical outer phase. No branch of a complex logarithm is used. -/
lemma pairPhaseIntegrand_split {m : ℕ} (X : Config m) (U : Config 1)
    {D d t : ℝ} (hD : D≠0) (ht : t≠d/D) :
    (pairCrossCoulomb X U t-pairCrossCoulomb X U 0)/(d-D*t) =
      ((pairCrossCoulomb X U (d/D)-pairCrossCoulomb X U 0)/D)/(d/D-t)+
        pairPhaseRegular X U D d t := by
  unfold pairPhaseRegular
  have hq : t-d/D≠0 := sub_ne_zero.2 ht
  have hq' : d/D-t≠0 := sub_ne_zero.2 ht.symm
  have hden : D*(d/D-t)=d-D*t := by field_simp
  have hden2 : (t-d/D)*D=-(d-D*t) := by field_simp <;> ring
  rw [dslope_of_ne _ ht,slope_def_field,neg_div,div_div,div_div,hden,hden2,div_neg,neg_neg]
  ring

/-- The positive logarithmic coordinate u=1-Dt/d makes the singular
derivative exactly -κ/(t*−t), yielding the factor u^κ in the phase. -/
lemma pairPhase_logDerivative {D d t : ℝ} (hD : 0<D) (hd : 0<d)
    (ht : t<d/D) :
    HasDerivAt (fun s : ℝ=>Real.log (1-D*s/d)) (-(1/(d/D-t))) t := by
  have hgap : 0<1-D*t/d := by
    rw [sub_pos,div_lt_iff₀ hd,one_mul]
    have h := (lt_div_iff₀ hD).1 ht
    linarith
  have hh : HasDerivAt (fun s : ℝ=>1-D*s/d) (-D/d) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul D).div_const d) using 1
    · rfl
    · ring
  convert (Real.hasDerivAt_log hgap.ne').comp t hh using 1
  · rfl
  · have hgap' : d/D-t≠0 := (sub_pos.2 ht).ne'
    field_simp [hD.ne',hd.ne',hgap.ne',hgap'] <;> ring

end MolecularGround
