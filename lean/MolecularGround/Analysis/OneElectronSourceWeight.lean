module
public import MolecularGround.Analysis.WeightedOperator
public import MolecularGround.Analysis.OneElectronSpectral
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- A weak L² solution at a negative energy acquires every subcritical weight
of its source. This follows from the unweighted level decomposition and the
weighted reduced inverse, and does not require any pre-existing
common weight of the family of solutions. -/
theorem hasWeight_of_oneElectron_source (levels : OneElectronLevels)
    (inverse : ReducedInverse) (mol : Molecule) {b t : ℝ}
    (hb : b<0) (ht : 0≤t) (ht' : t<Real.sqrt (-2*b))
    {u f : R3→ℂ} (hu : HasWeight 0 u) (hf : HasWeight t f)
    (h : IsWeakSolution mol (b:ℂ) u f) : HasWeight t u := by
  classical
  have h0b : 0<Real.sqrt (-2*b) := Real.sqrt_pos.2 (by linarith)
  have hf0 := hf.mono ht
  obtain ⟨P,R,hPR,hP⟩ := exists_isReducedInverse levels inverse mol hb le_rfl h0b
  have hsol := (solves_toWeighted_iff le_rfl hu hf0).2 h
  have hP_f := hPR.eq_zero _ _ hsol
  obtain ⟨pf,hpf,hpfEq⟩ := hP f hf0
  have hpf0 : HasWeight 0 pf := hpf.1.hasWeight levels hb h0b
  have hpfEq0 : toWeighted 0 pf=toWeighted 0 (fun _=>0) := by
    rw [toWeighted_zero,hpfEq,hP_f]
  have hpfzero := ae_eq_of_toWeighted_eq hpf0 hasWeight_zero hpfEq0
  have horth (v : R3→ℂ) (hv : IsBoundState mol b v) :
      ∫ y,inner ℂ (v y) (f y)=0 := by
    have heq := hpf.2 v hv
    rw [← heq]
    apply integral_congr_ae
    filter_upwards [hpfzero] with y hy
    simp [hy]
  obtain ⟨K,hK⟩ := inverse mol b t hb ht ht'
  obtain ⟨z,hz,hzW,hzeq,hzorth,-,-⟩ := hK f hf horth
  have hzWeight : HasWeight t z := hzW.1
  have hz0 := hzWeight.mono ht
  have hzs := (isWeakSolution_iff (hz0.memLp le_rfl) (hf0.memLp le_rfl)).2 hzeq
  have hzs0 := (solves_toWeighted_iff le_rfl hz0 hf0).2 hzs
  obtain ⟨pz,hpz,hpzEq⟩ := hP z hz0
  have hzeroPart : IsLevelPart mol b z (fun _=>0) :=
    ⟨Or.inl rfl,fun v hv => by simpa using hzorth v hv⟩
  have hpzZero : pz=0 := by
    obtain ⟨v,hv,huniq⟩ := exists_unique_levelPart_of_levels levels mol hb (hz0.memLp le_rfl)
    exact (huniq pz hpz).trans (huniq _ hzeroPart).symm
  have hP_z : P (toWeighted 0 z)=0 := by
    rw [← hpzEq,hpzZero]
    exact toWeighted_zero
  have hR_f : R (toWeighted 0 f)=toWeighted 0 z := by
    have h' := hPR.eq_add _ _ hzs0
    rw [hP_z,zero_add] at h'
    exact h'.symm
  obtain ⟨p,hp,hpEq⟩ := hP u hu
  have hpW := hp.1.hasWeight levels hb ht'
  have hsum : toWeighted 0 u=toWeighted 0 (fun y=>p y+z y) := by
    rw [show toWeighted 0 (fun y=>p y+z y)=toWeighted 0 p+toWeighted 0 z from
      toWeighted_add (hpW.mono ht) hz0,hpEq,←hR_f]
    exact hPR.eq_add _ _ hsol
  have hsum0 : HasWeight 0 (fun y=>p y+z y) := (hpW.add hzWeight).mono ht
  exact (hpW.add hzWeight).congr (ae_eq_of_toWeighted_eq hu hsum0 hsum).symm

/-- The weighted solution can be chosen continuous and H²; this is the
representation needed for each fixed-total-degree space. -/
theorem exists_weightedRep_of_oneElectron_source (levels : OneElectronLevels)
    (inverse : ReducedInverse) (mol : Molecule) {b t : ℝ}
    (hb : b<0) (ht : 0≤t) (ht' : t<Real.sqrt (-2*b))
    {u f : R3→ℂ} (hu : HasWeight 0 u) (hf : HasWeight t f)
    (h : IsWeakSolution mol (b:ℂ) u f) :
    ∃ v, Continuous v ∧ IsWeightedH2 t v ∧ u=ᵐ[volume] v := by
  have hu' := hasWeight_of_oneElectron_source levels inverse mol hb ht ht' hu hf h
  have hsol := (solves_toWeighted_iff ht hu' hf).2 h
  obtain ⟨c,e,he⟩ := exists_regular inverse mol ht
  obtain ⟨v,hv,hvW,hvEq,-⟩ := he b (toWeighted t u) (toWeighted t f) hsol
  exact ⟨v,hv,hvW,ae_eq_of_toWeighted_eq hu' hvW.1 hvEq.symm⟩

end MolecularGround
