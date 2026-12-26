module
public import MolecularGround.Analysis.PairAdmissibleAlgebra
public import MolecularGround.Analysis.PairLeadingAdmissible
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E}

lemma pairRatioZpow_admissible {T : ℝ} (hT : 0<T) (q : ℤ) :
    IsPairAdmissibleRatio V T (fun p : E×ℝ=>p.2^q) q := by
  refine ⟨fun a _ t ht=>IsSmoothAnalyticSectionAt.of_analyticAt (analyticAt_snd.zpow ht.1.ne'),fun a _=>?_,fun a _=>?_⟩
  · simpa using IsSmoothLaurentSectionAt.zpow_mul_log_pow (a₀:=a) q 0
  · refine ⟨0,IsSmoothLaurentSectionAt.of_section (IsSmoothAnalyticSectionAt.of_analyticAt ?_)⟩
    have h : AnalyticAt ℝ (fun p : E×ℝ=>T*(1-p.2)) (a,0) :=
      analyticAt_const.mul (analyticAt_const.sub analyticAt_snd)
    exact h.zpow (by simpa using hT.ne')

lemma pairUnitZpow_admissible {T : ℝ} (hT : 0<T) (q : ℤ) :
    IsPairAdmissibleRatio V T (fun p : E×ℝ=>(1-p.2/T)^q) 0 := by
  have h (a : E) {t : ℝ} (ht : t<T) :
      AnalyticAt ℝ (fun p : E×ℝ=>(1-p.2/T)^q) (a,t) :=
    (IsPairAdmissibleRatio.analyticAt_one_sub_div _).zpow (sub_pos.2 ((div_lt_one hT).2 ht)).ne'
  refine ⟨fun a _ t ht=>IsSmoothAnalyticSectionAt.of_analyticAt (h a ht.2),
    fun a _=>IsSmoothLaurentSectionAt.of_section (.of_analyticAt (h a hT)),fun a _=>?_⟩
  refine ⟨q,(IsSmoothLaurentSectionAt.zpow_mul_log_pow (a₀:=a) q 0).congr (.of_forall fun p=>?_)⟩
  beta_reduce
  rw [mul_div_cancel_left₀ _ hT.ne',sub_sub_cancel,pow_zero,mul_one]

lemma pairRegularUnit_admissible {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) {V : Set (Config m×Config 1)} (hnp : V⊆pairNonparallel m) :
    IsPairAdmissibleRatio V (d/D) (fun p=>pairPhaseRegularUnit D d p.1 p.2) 0 := by
  apply IsPairAdmissibleRatio.of_analyticAt (div_pos hd hD)
  intro a ha t ht
  obtain ⟨δ,hδ,hTube⟩ := pairNonparallel_tube (hnp ha)
  let l := (-1:ℝ)
  let r := d/D+1
  have hzero : (0:ℝ)∈Set.Ioo l r := ⟨by norm_num [l],by dsimp [r]; positivity⟩
  have hT : d/D∈Set.Ioo l r := ⟨lt_trans (by norm_num [l] : l<0) (div_pos hd hD),by dsimp [r]; linarith⟩
  exact pairPhaseRegularUnit_joint_analyticAt hD hδ hzero hT a
    (fun b hb s _=>hTube b hb s) t ⟨hzero.1.trans_le ht.1,ht.2.trans_lt hT.2⟩

lemma pairRegularUnitInv_admissible {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) {V : Set (Config m×Config 1)} (hnp : V⊆pairNonparallel m) :
    IsPairAdmissibleRatio V (d/D) (fun p=>(pairPhaseRegularUnit D d p.1 p.2)⁻¹) 0 := by
  apply IsPairAdmissibleRatio.of_analyticAt (div_pos hd hD)
  intro a ha t ht
  obtain ⟨δ,hδ,hTube⟩ := pairNonparallel_tube (hnp ha)
  let l := (-1:ℝ)
  let r := d/D+1
  have hzero : (0:ℝ)∈Set.Ioo l r := ⟨by norm_num [l],by dsimp [r]; positivity⟩
  have hT : d/D∈Set.Ioo l r := ⟨lt_trans (by norm_num [l] : l<0) (div_pos hd hD),by dsimp [r]; linarith⟩
  exact (pairPhaseRegularUnit_joint_analyticAt hD hδ hzero hT a
    (fun b hb s _=>hTube b hb s) t ⟨hzero.1.trans_le ht.1,ht.2.trans_lt hT.2⟩).inv
      (pairPhaseRegularUnit_pos D d a t).ne'

/-- The integrating factor after removing the common fractional phase. -/
def pairReducedFactor {m : ℕ} (D d : ℝ) (j i : ℕ) (p : (Config m×Config 1)×ℝ) : ℝ :=
  p.2^i * (1-p.2/(d/D))^(-(i+j:ℕ):ℤ) * pairPhaseRegularUnit D d p.1 p.2

lemma pairReducedFactor_admissible {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ)
    {V : Set (Config m×Config 1)} (hnp : V⊆pairNonparallel m) :
    IsPairAdmissibleRatio V (d/D) (pairReducedFactor D d j i) i := by
  have hT := div_pos hd hD
  have h := (pairRatioZpow_admissible (V:=V) hT (i:ℤ)).smul
    ((pairUnitZpow_admissible (V:=V) hT (-(i+j:ℕ):ℤ)).smul (pairRegularUnit_admissible hD hd hnp))
  unfold pairReducedFactor
  simpa [smul_eq_mul,mul_assoc] using h

/-- The inverse primitive weight, with its exact left lower power. -/
def pairReducedPrimitiveWeight {m : ℕ} (D d : ℝ) (j i : ℕ) (p : (Config m×Config 1)×ℝ) : ℝ :=
  d⁻¹ * p.2^(-(i+1:ℕ):ℤ) * (1-p.2/(d/D))^(((i+j:ℕ):ℤ)-1) *
    (pairPhaseRegularUnit D d p.1 p.2)⁻¹

lemma pairReducedPrimitiveWeight_admissible {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ)
    {V : Set (Config m×Config 1)} (hnp : V⊆pairNonparallel m) :
    IsPairAdmissibleRatio V (d/D) (pairReducedPrimitiveWeight D d j i) (-(i+1:ℕ):ℤ) := by
  have hT := div_pos hd hD
  have h := ((pairRatioZpow_admissible (V:=V) hT (-(i+1:ℕ):ℤ)).smul
    ((pairUnitZpow_admissible (V:=V) hT (((i+j:ℕ):ℤ)-1)).smul (pairRegularUnitInv_admissible hD hd hnp))).const_smul d⁻¹
  unfold pairReducedPrimitiveWeight
  simpa [smul_eq_mul,mul_assoc] using h

lemma pairReducedFactor_physical {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) (a : Config m×Config 1)
    {t : ℝ} (ht : t<d/D) :
    pairPhysicalFactor D d j i a t =
      pairReducedFactor D d j i (a,t)*Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) := by
  rw [pairPhysicalFactor_eq_zpow hD hd j i a ht]
  unfold pairReducedFactor
  rw [show t/(d/D)=D*t/d by rw [div_div_eq_mul_div,mul_comm]]

lemma pairReducedPrimitiveWeight_eq {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) (a : Config m×Config 1)
    {t : ℝ} (ht : 0<t) (ht' : t<d/D) :
    pairReducedPrimitiveWeight D d j i (a,t) =
      Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d))/
        ((d-D*t)*t*pairPhysicalFactor D d j i a t) := by
  rw [pairReducedFactor_physical hD hd j i a ht']
  unfold pairReducedPrimitiveWeight pairReducedFactor
  let u := 1-t/(d/D)
  have hu : 0<u := sub_pos.2 ((div_lt_one (div_pos hd hD)).2 ht')
  have hx : d-D*t=d*u := by dsimp [u]; field_simp [hd.ne',hD.ne'] <;> ring
  rw [hx]
  change d⁻¹*t^(-(i+1:ℕ):ℤ)*u^(((i+j:ℕ):ℤ)-1)*_ =
    _/(d*u*t*(t^i*u^(-(i+j:ℕ):ℤ)*_*_))
  rw [zpow_sub₀ hu.ne',zpow_neg,zpow_natCast,zpow_natCast]
  push_cast
  field_simp [ht.ne',hu.ne',hd.ne',(pairPhaseRegularUnit_pos D d a t).ne',Real.exp_ne_zero]
  rw [pow_succ]
  have hc : u^i*u^j*u^(-(i:ℤ)-(j:ℤ))=1 := by
    rw [←zpow_natCast u i,←zpow_natCast u j,←zpow_add₀ hu.ne',←zpow_add₀ hu.ne']
    have he : (i:ℤ)+j+(-(i:ℤ)-(j:ℤ))=0 := by ring
    rw [he,zpow_zero]
  calc
    _ = (u^i*u^j*u^(-(i:ℤ)-(j:ℤ)))*(t*t^i) := by ring
    _ = _ := by rw [hc,one_mul]; ring

end MolecularGround
