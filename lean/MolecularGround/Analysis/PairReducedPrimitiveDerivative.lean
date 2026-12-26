module
public import MolecularGround.Analysis.PairUnitTransport
public import MolecularGround.Analysis.PairPrimitiveFactors
open Filter Topology Set
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}

/-- Primitive equation at an interior point, without assuming
a global admissible continuation of the (local) function being differentiated. -/
theorem pairReducedPrimitive_hasDerivAt {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (r i : ℕ) {a : Config m×Config 1} (ha : a∈pairNonparallel m)
    {t : ℝ} (ht : t∈Ioo 0 (d/D))
    {f : (Config m×Config 1)×ℝ→ℝ→ℂ} (τ : ℝ)
    (hf : DifferentiableAt ℝ (fun s=>f (a,s) τ) t) {G : ℂ}
    (he : pairTransport D d r i f (a,t) τ=G) :
    HasDerivAt (fun s=>f (a,s) τ/(pairReducedFactor D d r i (a,s):ℂ))
      (pairReducedPrimitiveWeight D d r i (a,t) • G) t := by
  let κ := pairPhaseResidue D d a
  let e := fun s : ℝ=>Real.exp (κ*Real.log (1-D*s/d))
  have hde : HasDerivAt e (Real.exp (κ*Real.log (1-D*t/d))*(κ*(-(1/(d/D-t))))) t :=
    (((pairPhase_logDerivative hD hd ht.2).const_mul κ).exp)
  have hB := hde.smul hf.hasDerivAt
  have hEq : let Q := pairCrossCoulomb (pairUnit a.1) (pairUnit a.2)
      ((d-D*t)*t) • (e t • deriv (fun s=>f (a,s) τ) t+
        (e t*(κ*(-(1/(d/D-t))))) • f (a,t) τ) +
        (t*(Q t-Q 0)-D*t*r-d*i) • (e t • f (a,t) τ)=e t • G := by
    rw [←he,pairTransport_eq_reduced hD hd _ _ _ _ ht.2]
    unfold pairReducedTransport pairReducedRatio pairTransportZero
    simp only [pairCrossNormalizedJoint,pairCrossJoint,smul_add,smul_sub,smul_smul]
    have hcoef : (d-D*t)*t*(e t*(κ*(-(1/(d/D-t)))))=e t*((d-D*t)*(t*κ/(d/D-t)))*(-1) := by ring
    rw [hcoef]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,κ]
    ring
  have hB' : HasDerivAt (fun s=>e s • f (a,s) τ)
      (e t • deriv (fun s=>f (a,s) τ) t+(e t*(κ*(-(1/(d/D-t))))) • f (a,t) τ) t := by
    exact hB
  have h0 : (0:ℝ)∈Ioo (-1) (d/D+1) := ⟨by norm_num,by positivity⟩
  have hT : d/D∈Ioo (-1) (d/D+1) := ⟨by linarith [div_pos hd hD],by linarith⟩
  have h := pairPhysicalPrimitive_hasDerivAt hD hd h0 hT a
    (fun s _=>pairNonparallel_domain ha s) r i ht.1 ht.2 hB' hEq
  have hmatch : (fun s=>e s • f (a,s) τ/(pairPhysicalFactor D d r i a s:ℂ))
      =ᶠ[𝓝 t] fun s=>f (a,s) τ/(pairReducedFactor D d r i (a,s):ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [pairReducedFactor_physical hD hd r i a hs.2]
    simp only [Complex.real_smul,Complex.ofReal_mul,e,κ]
    field_simp [Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)]
  have hh := h.congr_of_eventuallyEq hmatch.symm
  convert hh using 1
  rw [pairReducedPrimitiveWeight_eq hD hd r i a ht.1 ht.2,Complex.real_smul]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,e,κ]
  field_simp [Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)]
end MolecularGround
