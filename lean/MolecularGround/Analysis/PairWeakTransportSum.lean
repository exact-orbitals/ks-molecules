module
public import MolecularGround.Analysis.PairWeakSourceSum
public import MolecularGround.Analysis.PairTransportContinuation
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

lemma pairTransport_eq_reduced {m : ℕ} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (r i : ℕ) (f : (Config m×Config 1)×ℝ→ℝ→ℂ) (a : Config m×Config 1)
    {t : ℝ} (ht : t<d/D) (τ : ℝ) :
    pairTransport D d r i f (a,t) τ = pairReducedTransport D d r i f (a,t) τ := by
  unfold pairTransport pairReducedTransport pairReducedRatio pairTransportZero
  have he : (d-D*t)*(t*pairPhaseResidue D d a/(d/D-t))=D*t*pairPhaseResidue D d a := by
    rw [←mul_div_assoc]
    apply (div_eq_iff (sub_pos.2 ht).ne').2
    -- normalize the sole pole factor
    field_simp [hD.ne']
  simp only [smul_sub,smul_smul,he]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast]
  ring

lemma pairTransport_linear_combination {m : ℕ} {ι : Type*} [Fintype ι]
    (D d : ℝ) (r i : ℕ) (z : ι→ℂ) (F : ι→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (a : Config m×Config 1) (t τ : ℝ)
    (hF : ∀ j,DifferentiableAt ℝ (fun s=>F j (a,s) τ) t) :
    pairTransport D d r i (fun p τ=>∑ j,z j*F j p τ) (a,t) τ =
      ∑ j,z j*pairTransport D d r i (F j) (a,t) τ := by
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(hF j).hasDerivAt.const_mul (z j))
  unfold pairTransport
  rw [hd.deriv]
  simp only [Complex.real_smul,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _=>by ring

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

theorem SecondExpansion.projected_transport_sum (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) (i : ℕ)
    {N : ℕ} (w : Fin N→R3→ℂ) (hw : ∀ j,MemLp (w j) 2 volume)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    {V : Set (Config m×Config 1)} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (hVC : ∀ a∈V,a.1∈C)
    (F : Fin N→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ j,IsPairAdmissiblePolynomial V (slow.rate/D) (F j) 0)
    (hc : ∀ j,HasPairExpansion V D slow.rate (F j) (fun n a=>E.shiftedLogPoly (w j) i n a.1 a.2))
    {a : Config m×Config 1} (ha : a∈V) (hX : ‖a.1‖=1) (hU : ‖a.2‖=1)
    (hco : ∀ n l₀ l,(E.doubleCoeff i n l₀ l a.1 a.2 ∘ oneConfig)=ᵐ[volume]
      fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) i n a.1 a.2) • w j y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,
      HasSum (fun n : ℕ=>(t^n:ℝ) • ∫ y,inner ℂ (φ y)
        (E.shiftedTransport i n (pairCharacteristicInnerLog D slow.rate τ t)
          (pairCharacteristicOuterLog D slow.rate τ t) a.1 a.2 (oneConfig y)))
      (Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) •
        ∑ j,(∫ y,inner ℂ (φ y) (w j y))*pairTransport D slow.rate slow.index i (F j) (a,t) τ) := by
  let z := fun j => ∫ y,inner ℂ (φ y) (w j y)
  let G := fun p τ=>∑ j,z j*F j p τ
  have hG : IsPairAdmissiblePolynomial V (slow.rate/D) G 0 :=
    .sum fun j=>(hF j).const_mul _
  obtain ⟨R,hR,hRsum⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (E.projected_coordinate_sum i w hw φ hφ F hc ha hco)
  obtain ⟨S,hS,hSode⟩ := E.exists_transportSum hD hC hm levels inverse hφ i (hVC _ ha) (hV' ha).2.1
  have ha' : a∈C ×ˢ ({0}ᶜ:Set (Config 1)) := ⟨hVC _ ha,(hV' ha).2.1⟩
  obtain ⟨J,hJs,hJ,hJG⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse i φ hφ
  obtain ⟨M,hMs,hM,hMG⟩ := E.shiftedTransportPoly_unit_growth hC hm φ hφ i ⟨J,hJs,hJ,hJG⟩
  obtain ⟨U,hUpos,hUsum⟩ := pairCharacteristicSum_summable_radius D slow.rate
    (fun n=>E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2)) M
    (fun n=>hM n a ha') (hMG a ha' [])
  filter_upwards [Ioo_mem_nhdsGT hR,Ioo_mem_nhdsGT hS,Ioo_mem_nhdsGT hUpos,
    Ioo_mem_nhdsGT (div_pos slow.rate_pos hD)] with t htR htS htU ht τ
  have hEq : (fun s=>Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*s/slow.rate)) • G (a,s) τ)
      =ᶠ[𝓝 t] pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) := by
    filter_upwards [isOpen_Ioo.mem_nhds htR] with s hs
    exact (hRsum hs τ).tsum_eq.symm
  have h := pairReducedTransport_eq_transport hD slow.rate_pos slow.index i hV hG ha ht.1 ht.2 τ
  dsimp only at h
  have hval := hEq.self_of_nhds
  dsimp only at hval
  rw [hEq.deriv_eq,hval] at h
  have hh := hSode τ t htS.1 htS.2
  dsimp only at hh
  unfold pairTransportZero pairCrossNormalizedJoint pairCrossJoint at h
  rw [hh] at h
  have hLin := pairTransport_linear_combination D slow.rate slow.index i z F a t τ
    (fun j=>((hF j).analyticAt_radial ha ht τ).differentiableAt)
  rw [←pairTransport_eq_reduced hD slow.rate_pos _ _ _ _ ht.2,hLin] at h
  have hsum := (hUsum t htU.1 htU.2 τ).hasSum
  change HasSum _ (pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedTransportPoly φ i n (pairUnit a.1) (pairUnit a.2)) t) at hsum
  rw [←h] at hsum
  convert hsum using 1
  funext n
  simp only [pairCharacteristicTerm,pairUnit_eq_self _ hX,pairUnit_eq_self _ hU,
    E.shiftedTransportPoly_eval φ hφ,Complex.real_smul,Complex.ofReal_pow]

end PairConeInitial
end MolecularGround
