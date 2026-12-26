module
public import MolecularGround.Analysis.PairAdmissibleTransport
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Exact conjugation of the characteristic derivative by the
fractional phase. The angular variables and τ are held fixed. -/
theorem pairReducedTransport_eq_transport {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ)
    {V : Set (Config m×Config 1)} (hV : IsOpen V)
    {f : (Config m×Config 1)×ℝ→ℝ→ℂ} {q : ℤ}
    (hf : IsPairAdmissiblePolynomial V (d/D) f q)
    {a : Config m×Config 1} (ha : a∈V) {t : ℝ} (ht : 0<t) (ht' : t<d/D) (τ : ℝ) :
    let e := fun s : ℝ=>Real.exp (pairPhaseResidue D d a*Real.log (1-D*s/d))
    e t • pairReducedTransport D d j i f (a,t) τ =
      ((d-D*t)*t) • deriv (fun s=>e s • f (a,s) τ) t+
        pairTransportZero D d j i (a,t) • (e t • f (a,t) τ) := by
  let κ := pairPhaseResidue D d a
  let e := fun s : ℝ=>Real.exp (κ*Real.log (1-D*s/d))
  have hf' := hf.differentiableAt hV ha ⟨ht,ht'⟩ τ
  have hdf : DifferentiableAt ℝ (fun s=>f (a,s) τ) t :=
    (HasFDerivAt.comp (g:=fun p=>f p τ) (f:=fun s=>(a,s)) t hf'.hasFDerivAt (hasFDerivAt_prodMk_right a t)).differentiableAt
  have hde : HasDerivAt e (Real.exp (κ*Real.log (1-D*t/d))*(κ*(-(1/(d/D-t))))) t :=
    (((pairPhase_logDerivative hD hd ht').const_mul κ).exp)
  have hder : HasDerivAt (fun s=>e s • f (a,s) τ) _ t := hde.smul hdf.hasDerivAt
  change e t • pairReducedTransport D d j i f (a,t) τ =
      ((d-D*t)*t) • deriv (fun s=>e s • f (a,s) τ) t+
        pairTransportZero D d j i (a,t) • (e t • f (a,t) τ)
  rw [hder.deriv]
  unfold pairReducedTransport pairReducedRatio
  change e t • ((d-D*t) • (t • deriv (fun s=>f (a,s) τ) t-
    (t*κ/(d/D-t)) • f (a,t) τ)+pairTransportZero D d j i (a,t) • f (a,t) τ)=_
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one]
  change _ = _
  ring

end MolecularGround
