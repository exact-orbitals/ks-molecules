module
public import MolecularGround.Analysis.JointLaurentMultiplier
public import MolecularGround.Analysis.LaurentLogEvaluation
open Filter Topology Metric
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact slot decomposition of a homogeneous joint power-series term. -/
lemma jointTerm_split (p : FormalMultilinearSeries ℝ (E×ℝ) F) (n : ℕ) (x : E×ℝ) :
    p n (fun _=>x)=∑ b : Fin n→Bool,p n (fun i=>jointProj (b i) x) := by
  have h := (p n).map_sum (fun (_ : Fin n) (b : Bool)=>jointProj b x)
  have he : (fun _ : Fin n=>∑ b : Bool,jointProj b x)=fun _=>x := by
    funext i
    rw [Fintype.sum_bool]
    simp [jointProj_apply]
  rwa [he] at h

/-- Scaling only the radial argument multiplies exactly by its number
of radial slots. No symmetric Taylor coefficient convention is needed. -/
lemma jointTerm_radial_scale (p : FormalMultilinearSeries ℝ (E×ℝ) F) (n : ℕ)
    (b : Fin n→Bool) (a : E) (t : ℝ) :
    p n (fun i=>jointProj (b i) (a,t))=
      t^(radialDegree b) • p n (fun i=>jointProj (b i) (a,1)) := by
  have he : (fun i=>jointProj (b i) (a,t))=
      fun i=>(if b i then t else 1) • jointProj (b i) (a,1) := by
    funext i
    cases h : b i <;> simp [h,jointProj_apply]
  rw [he,(p n).map_smul_univ]
  congr 1
  unfold radialDegree
  rw [Finset.prod_ite]
  simp

lemma jointRadialMultiplier_apply (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (w : ℕ→ℝ) (n : ℕ) (a : E) (t : ℝ) :
    jointRadialMultiplier p w n (fun _=>(a,t))=
      ∑ b : Fin n→Bool,(w (radialDegree b)*t^(radialDegree b)) •
        p n (fun i=>jointProj (b i) (a,1)) := by
  simp only [jointRadialMultiplier,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro b hb
  rw [jointTerm_radial_scale,smul_smul]

/-- The exact termwise primitive after resolving the finite radial
polynomial degree of each total joint Taylor term. -/
def jointPrimitiveTerm (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (m : ℤ) (j n : ℕ) (a : E) (t : ℝ) : F :=
  ∑ b : Fin n→Bool,
    logLaurentPrimitive (m+(radialDegree b:ℤ)) j t •
      p n (fun i=>jointProj (b i) (a,1))

lemma jointPrimitiveTerm_hasDerivAt (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (m : ℤ) (j n : ℕ) (a : E) {t : ℝ} (ht : 0<t) :
    HasDerivAt (jointPrimitiveTerm p m j n a)
      ((t^m*Real.log t^j) • p n (fun _=>(a,t))) t := by
  unfold jointPrimitiveTerm
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun b (_ : b∈(Finset.univ:Finset (Fin n→Bool)))=>
      (logLaurentPrimitive_hasDerivAt (m+(radialDegree b:ℤ)) j ht).smul_const
        (p n (fun i=>jointProj (b i) (a,1))))
  refine h.congr_deriv ?_
  rw [jointTerm_split,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [jointTerm_radial_scale p n b a t,smul_smul,zpow_add₀ ht.ne',zpow_natCast]
  congr 1
  ring

/-- The primitive term is exactly the finite log-power
combination of the bounded radial Taylor multipliers. -/
lemma jointPrimitiveTerm_eq (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (m : ℤ) (j n : ℕ) (a : E) {t : ℝ} (ht : 0<t) :
    jointPrimitiveTerm p m j n a t =
      t^(m+1) • ∑ k∈Finset.range (j+2),Real.log t^k •
        jointRadialMultiplier p (fun q=>LaurentLogSeries.primitiveLogCoeff (m+(q:ℤ)) j k) n
          (fun _=>(a,t)) := by
  unfold jointPrimitiveTerm
  simp_rw [jointRadialMultiplier_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [←Finset.sum_smul]
  congr 1
  rw [LaurentLogSeries.primitive_eval (m+(radialDegree b:ℤ)) j (j+1) (by omega)]
  -- reorganize each scalar term
  apply Finset.sum_congr rfl
  intro k hk
  have he : t^(m+(radialDegree b:ℤ)+1)=t^(m+1)*t^(radialDegree b) := by
    rw [show m+(radialDegree b:ℤ)+1=(m+1)+(radialDegree b:ℤ) by omega,
      zpow_add₀ ht.ne',zpow_natCast]
  rw [he]
  ring

end MolecularGround
