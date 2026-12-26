module
public import MolecularGround.Analysis.PairPhaseNormalizedRegular
public import MolecularGround.Analysis.JointAnalyticIntegralGlobal
open Filter Topology Metric MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

/-- The residue and the jointly analytic positive regular part of the
Coulomb characteristic phase. The tube assumption is simply
noncollision throughout a slightly enlarged ratio interval. -/
def pairPhaseResidue {m : ℕ} (D d : ℝ) (a : Config m×Config 1) : ℝ :=
  (pairCrossNormalizedJoint (a,d/D)-pairCrossNormalizedJoint (a,0))/D

def pairPhaseRegularUnit {m : ℕ} (D d : ℝ) (a : Config m×Config 1) (t : ℝ) : ℝ :=
  Real.exp (- ∫ s in 0..t,pairPhaseNormalizedRegular D d (a,s))

def pairPhysicalPhase {m : ℕ} (D d : ℝ) (a : Config m×Config 1) (t : ℝ) : ℝ :=
  pairPhaseRegularUnit D d a t * Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d))

lemma pairPhaseRegularUnit_pos {m : ℕ} (D d : ℝ) (a : Config m×Config 1) (t : ℝ) :
    0<pairPhaseRegularUnit D d a t := Real.exp_pos _

/-- The positive analytic unit extends through both endpoints; no
angular pointwise-to-uniform inference is needed. -/
theorem pairPhaseRegularUnit_joint_analyticAt {m : ℕ} {D d δ l r : ℝ}
    (hD : 0<D) (hδ : 0<δ) (h0 : (0:ℝ)∈Set.Ioo l r) (hT : d/D∈Set.Ioo l r)
    (a₀ : Config m×Config 1)
    (hTube : ∀ a,‖a-a₀‖<δ → ∀ s∈Set.Ioo l r,(a,s)∈pairCrossNormalizedDomain m) :
    ∀ t∈Set.Ioo l r, AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>
      pairPhaseRegularUnit D d p.1 p.2) (a₀,t) := by
  intro t ht
  have hf (a : Config m×Config 1) (ha : ‖a-a₀‖<δ) (s : ℝ) (hs : s∈Set.Ioo l r) :
      AnalyticAt ℝ (pairPhaseNormalizedRegular D d) (a,s) :=
    pairPhaseNormalizedRegular_analyticAt hD.ne' (hTube a ha s hs) (hTube a ha _ hT)
  have hh := jointAnalyticIntegral_global (pairPhaseNormalizedRegular D d) a₀ hδ h0 hf t ht
  exact hh.neg.rexp

/-- Exact scalar derivative of q(t)=u^κ times the jointly analytic
regular unit. This is the integrating factor needed in Eq. (7). -/
theorem pairPhysicalPhase_hasDerivAt {m : ℕ} {D d l r : ℝ}
    (hD : 0<D) (hd : 0<d) (h0 : (0:ℝ)∈Set.Ioo l r) (hT : d/D∈Set.Ioo l r)
    (a : Config m×Config 1)
    (hTube : ∀ s∈Set.Ioo l r,(a,s)∈pairCrossNormalizedDomain m)
    {t : ℝ} (ht : 0<t) (ht' : t<d/D) :
    HasDerivAt (pairPhysicalPhase D d a)
      (-((pairCrossCoulomb (pairUnit a.1) (pairUnit a.2) t-
        pairCrossCoulomb (pairUnit a.1) (pairUnit a.2) 0)/(d-D*t))*pairPhysicalPhase D d a t) t := by
  let f := fun s=>pairPhaseNormalizedRegular D d (a,s)
  have htI : t∈Set.Ioo l r := ⟨h0.1.trans ht,ht'.trans hT.2⟩
  have hc : ContinuousOn f (Set.Ioo l r) := by
    intro s hs
    have hh := pairPhaseNormalizedRegular_analyticAt hD.ne' (hTube s hs) (hTube _ hT)
    exact (hh.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hsub : Set.uIcc (0:ℝ) t⊆Set.Ioo l r := by
    rw [Set.uIcc_of_le ht.le]
    intro s hs
    exact ⟨h0.1.trans_le hs.1,hs.2.trans_lt htI.2⟩
  have hI : IntervalIntegrable f volume 0 t := (hc.mono hsub).intervalIntegrable
  have hInt := intervalIntegral.integral_hasDerivAt_right hI
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t htI)
    (hc.continuousAt (isOpen_Ioo.mem_nhds htI))
  have hunit := hInt.neg.exp
  have hlog := (pairPhase_logDerivative hD hd ht').const_mul (pairPhaseResidue D d a)
  have hp := hunit.mul hlog.exp
  have hreg : f t=pairPhaseRegular (pairUnit a.1) (pairUnit a.2) D d t :=
    pairPhaseNormalizedRegular_eq ht'.ne (hTube t htI) (hTube _ hT)
  have hsplit := pairPhaseIntegrand_split (pairUnit a.1) (pairUnit a.2) hD.ne' ht'.ne
  change _=(pairPhaseResidue D d a)/(d/D-t)+_ at hsplit
  convert hp using 1
  · rfl
  · unfold pairPhysicalPhase pairPhaseRegularUnit
    rw [hsplit,←hreg]
    simp only [Pi.neg_apply,f]
    ring
end MolecularGround
