module
public import MolecularGround.Analysis.PairSecondWeight
public import MolecularGround.Analysis.MarginalRate
public import MolecularGround.Analysis.OneElectronConfig
public import MolecularGround.ConeExpansions
open MeasureTheory Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Canonical second removal: electron zero leaves, electron one stays. -/
def pairDivision : Division 2 1 1 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := fun i => if i=0 then .inl 0 else .inr 0
  left_inv := by
    rintro (i|i)
    · have hi : i=0 := Subsingleton.elim _ _
      simp [hi]
    · have hi : i=0 := Subsingleton.elim _ _
      simp [hi]
  right_inv := by intro i; fin_cases i <;> simp

@[simp] lemma pairDivision_inl (i : Fin 1) : pairDivision (.inl i)=0 := rfl
@[simp] lemma pairDivision_inr (i : Fin 1) : pairDivision (.inr i)=1 := rfl

lemma norm_config_one_pos (X : Config 1) : ‖X‖=‖pos X 0‖ := by
  obtain ⟨x,rfl⟩ := oneConfig.surjective X
  rw [oneConfig.norm_map,pos_oneConfig]

@[simp] lemma pairDivision_norm_leaving (x : Config 2) :
    ‖pairDivision.leaving x‖=‖pos x 0‖ := by
  rw [norm_config_one_pos,Division.pos_leaving,pairDivision_inl]

@[simp] lemma pairDivision_norm_staying (x : Config 2) :
    ‖pairDivision.staying x‖=‖pos x 1‖ := by
  rw [norm_config_one_pos,Division.pos_staying,pairDivision_inr]

/-- For one tag the full punctured configuration space is an open cone of
separated directions. -/
theorem isDirectionCone_single : IsDirectionCone ({0}ᶜ : Set (Config 1)) := by
  refine ⟨isOpen_compl_singleton,?_,fun t ht X hX => smul_ne_zero ht.ne' hX,
    fun X hX => ⟨fun i => ?_,fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩⟩
  · refine ⟨oneConfig (EuclideanSpace.single 0 1),?_⟩
    simp
  · have hi : i=0 := Subsingleton.elim _ _
    subst i
    intro h
    apply hX
    exact norm_eq_zero.1 (by rw [norm_config_one_pos,h,norm_zero])

theorem coneOver_single_sphere :
    coneOver (sphere (0:Config 1) 1) = ({0}ᶜ : Set (Config 1)) := by
  ext X
  constructor
  · rintro ⟨t,ht,Y,hY,rfl⟩
    have hY' : ‖Y‖=1 := by simpa [mem_sphere] using hY
    exact smul_ne_zero ht.ne' (fun h0 => by simp [h0] at hY')
  · intro hX
    have hr := norm_pos_iff.2 hX
    refine ⟨‖X‖,hr,(‖X‖⁻¹:ℝ) • X,?_,?_⟩
    · simp [mem_sphere,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hr.le),inv_mul_cancel₀ hr.ne']
    · rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

lemma hasStayingWeight_of_joint {u : Config 2 → ℂ} {D β : ℝ} (hβ : 0 < β)
    (hm : ∀ t, t < D  →  MemLp (fun x => ExteriorWeight.jointWeight t β x • u x) 2 volume) :
    HasStayingWeight pairDivision D ({0}ᶜ:Set (Config 1)) u := by
  intro K hK hc
  refine ⟨β,hβ,fun ε hε => ?_⟩
  simpa only [pairDivision_norm_leaving,pairDivision_norm_staying,ExteriorWeight.jointWeight]
    using (hm (D-ε) (by linarith)).restrict {x : Config 2 | pairDivision.leaving x ∈ coneOver K}

lemma hasFasterDecay_of_joint {u : Config 2 → ℂ} {D c : ℝ} (hc : 0 < c)
    (hm : MemLp (fun x => ExteriorWeight.jointWeight (D+c) c x • u x) 2 volume) :
    HasFasterDecay pairDivision D ({0}ᶜ:Set (Config 1)) u := by
  intro K hK hcomp
  refine ⟨c,hc,?_⟩
  simpa only [pairDivision_norm_leaving,pairDivision_norm_staying,ExteriorWeight.jointWeight]
    using hm.restrict {x : Config 2 | pairDivision.leaving x ∈ coneOver K}

/-- Local faster decay on all directions of the single tag gives a strictly
better global marginal weight. The measure-zero axis need not be discarded:
its exponential marginal is simply 1, so the unweighted bound suffices. -/
theorem HasFasterDecay.exists_better_marginal {u : Config 2 → ℂ} {D : ℝ}
    (h : HasFasterDecay pairDivision D ({0}ᶜ:Set (Config 1)) u)
    (hu : MemLp u 2 volume) :
    ∃ c>0, MemLp (fun x => Real.exp ((D+c)*‖pos x 0‖) • u x) 2 volume := by
  have hK : sphere (0:Config 1) 1 ⊆ ({0}ᶜ:Set (Config 1)) := by
    intro X hX
    have hr : ‖X‖=1 := by simpa [mem_sphere] using hX
    exact fun h0 => by rw [h0,norm_zero] at hr; norm_num at hr
  obtain ⟨c,hc,hm⟩ := h _ hK (isCompact_sphere _ _)
  rw [coneOver_single_sphere] at hm
  let U : Set (Config 2) := {x | pairDivision.leaving x ∈ ({0}ᶜ : Set (Config 1))}
  have hU : MeasurableSet U :=
    (isOpen_compl_singleton.preimage pairDivision.continuous_leaving).measurableSet
  let v := fun x : Config 2 => Real.exp ((D+c)*‖pos x 0‖) • u x
  have hV : MemLp v 2 (volume.restrict U) := by
    refine hm.mono ((Real.continuous_exp.comp ((continuous_pos (0:Fin 2)).norm.const_mul (D+c))).aestronglyMeasurable.smul
      (hu.restrict U).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [v,norm_smul,Real.norm_eq_abs,Real.abs_exp,pairDivision_norm_leaving,pairDivision_norm_staying]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc.le (norm_nonneg (pos x 1))])) (norm_nonneg _)
  have hV' : MemLp v 2 (volume.restrict Uᶜ) := by
    refine (hu.restrict Uᶜ).ae_eq ?_
    filter_upwards [ae_restrict_mem hU.compl] with x hx
    have hh : pairDivision.leaving x=0 := by simpa [U] using hx
    have hz : ‖pos x 0‖=0 := by rw [← pairDivision_norm_leaving,hh,norm_zero]
    simp [v,hz]
  refine ⟨c,hc,?_⟩
  rw [← Measure.restrict_add_restrict_compl (μ := volume) hU]
  exact hV.add_measure hV'

end MolecularGround
