module
public import MolecularGround.Analysis.PairCrossJetAngle
public import MolecularGround.Analysis.PairJetGeometric
open Filter Topology Metric
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary radial Taylor coefficient of a complex-valued real-analytic
function, as a function of its angular parameter. -/
def complexRadialTaylor (h : E×ℝ→ℂ) (n : ℕ) (a : E) : ℂ :=
  (radialTaylorCoeff ((0:E),1) (fun p=> (h p).re) n (a,0):ℂ)+
    (radialTaylorCoeff ((0:E),1) (fun p=>(h p).im) n (a,0):ℂ)*Complex.I

lemma complexRadialTaylor_smooth {h : E×ℝ→ℂ} {a : E}
    (ha : AnalyticAt ℝ h (a,0)) (n : ℕ) :
    ContDiffAt ℝ ∞ (complexRadialTaylor h n) a := by
  obtain ⟨r,hr,hh⟩ := ha.exists_ball_analyticOnNhd
  let L : E→L[ℝ](E×ℝ) := (ContinuousLinearMap.id ℝ E).prod 0
  have hL : L a=(a,0) := by simp [L]
  have hx : L a∈ball (a,0) r := by rw [hL]; exact mem_ball_self hr
  have hre : ∀ x∈ball (a,0) r,AnalyticAt ℝ (fun p=> (h p).re) x :=
    fun x hx=>(Complex.reCLM.analyticAt _).comp (hh x hx)
  have him : ∀ x∈ball (a,0) r,AnalyticAt ℝ (fun p=> (h p).im) x :=
    fun x hx=>(Complex.imCLM.analyticAt _).comp (hh x hx)
  have h1 := radialTaylorCoeff_analyticAt isOpen_ball hre hx ((0:E),1) n
  have h2 := radialTaylorCoeff_analyticAt isOpen_ball him hx ((0:E),1) n
  have h1' := (Complex.ofRealCLM.analyticAt _).comp (h1.comp (L.analyticAt a))
  have h2' := (Complex.ofRealCLM.analyticAt _).comp (h2.comp (L.analyticAt a))
  exact (h1'.add (h2'.mul (analyticAt_const (v:=Complex.I)))).contDiffAt

lemma complexRadialTaylor_geometric {h : E×ℝ→ℂ} {a : E}
    (ha : AnalyticAt ℝ h (a,0)) :
    ∃ C>0,∃ B>0,∀ n,‖complexRadialTaylor h n a‖≤C*B^n := by
  have hr : AnalyticAt ℝ (fun p=> (h p).re) (a,0) := (Complex.reCLM.analyticAt _).comp ha
  have hi : AnalyticAt ℝ (fun p=> (h p).im) (a,0) := (Complex.imCLM.analyticAt _).comp ha
  obtain ⟨C,hC,B,hB,hc⟩ := directionalWord_coeff_geometric (v:=((0:E),1)) hr []
  obtain ⟨C',hC',B',hB',hc'⟩ := directionalWord_coeff_geometric (v:=((0:E),1)) hi []
  refine ⟨C+C',by positivity,max B B',by positivity,fun n=>?_⟩
  have h1 : ‖radialTaylorCoeff ((0:E),1) (fun p=>(h p).re) n (a,0)‖≤C*B^n := hc n
  have h2 : ‖radialTaylorCoeff ((0:E),1) (fun p=>(h p).im) n (a,0)‖≤C'*B'^n := hc' n
  unfold complexRadialTaylor
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  calc
    _ ≤ C*B^n+C'*B'^n := add_le_add h1 h2
    _ ≤ C*(max B B')^n+C'*(max B B')^n := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (le_max_left _ _) _) hC.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB'.le (le_max_right _ _) _) hC'.le)
    _ = _ := by ring

/-- Exact convergent radial Taylor expansion, using only the real
analytic scalar power-series theorem and derivative coordinates. -/
theorem complexRadialTaylor_hasSum {h : E×ℝ→ℂ} {a : E} (ha : AnalyticAt ℝ h (a,0)) :
    ∃ R>0,∀ t,|t|<R → HasSum (fun n=>t^n • complexRadialTaylor h n a) (h (a,t)) := by
  let hr : ℝ→ℝ := fun t=>(h (a,t)).re
  let hi : ℝ→ℝ := fun t=>(h (a,t)).im
  have hpath : AnalyticAt ℝ (fun t : ℝ=>(a,t)) 0 := analyticAt_const.prod analyticAt_id
  have hhr : AnalyticAt ℝ hr 0 := ((Complex.reCLM.analyticAt _).comp ha).comp hpath
  have hhi : AnalyticAt ℝ hi 0 := ((Complex.imCLM.analyticAt _).comp ha).comp hpath
  obtain ⟨r,hrp⟩ := hhr.hasFPowerSeriesAt
  obtain ⟨s,hsp⟩ := hhi.hasFPowerSeriesAt
  obtain ⟨R,hR,hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrp.r_pos
  obtain ⟨S,hS,hSs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsp.r_pos
  have hR0 : 0<(R:ℝ) := by exact_mod_cast hR
  have hS0 : 0<(S:ℝ) := by exact_mod_cast hS
  refine ⟨min R S,lt_min hR0 hS0,fun t ht=>?_⟩
  have hmemr : t∈eball (0:ℝ) r := by
    apply eball_subset_eball hRr.le
    rw [eball_coe,mem_ball,Real.dist_eq,sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have hmems : t∈eball (0:ℝ) s := by
    apply eball_subset_eball hSs.le
    rw [eball_coe,mem_ball,Real.dist_eq,sub_zero]
    exact ht.trans_le (min_le_right _ _)
  have hr' : HasSum (fun n=>t^n*radialTaylorCoeff ((0:E),1) (fun p=>(h p).re) n (a,0)) (hr t) := by
    convert hrp.hasSum hmemr using 1
    · funext n
      simp [radialTaylorCoeff,FormalMultilinearSeries.ofScalars_apply_eq,hr,mul_comm]
    · simp
  have hi' : HasSum (fun n=>t^n*radialTaylorCoeff ((0:E),1) (fun p=>(h p).im) n (a,0)) (hi t) := by
    convert hsp.hasSum hmems using 1
    · funext n
      simp [radialTaylorCoeff,FormalMultilinearSeries.ofScalars_apply_eq,hi,mul_comm]
    · simp
  have hh := (hr'.map Complex.ofRealCLM Complex.ofRealCLM.continuous).add
    ((hi'.map Complex.ofRealCLM Complex.ofRealCLM.continuous).mul_right Complex.I)
  convert hh using 1
  · funext n
    simp only [complexRadialTaylor,Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.real_smul]
    ring
  · exact (Complex.re_add_im (h (a,t))).symm

end MolecularGround
