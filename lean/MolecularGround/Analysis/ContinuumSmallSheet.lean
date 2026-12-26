module
public import MolecularGround.Analysis.ContinuumSmallSheetScalar
public import MolecularGround.Analysis.ContinuumEdgeScalarBound
public import MolecularGround.Proofs.SheetJump
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1500000 in
theorem Molecule.continuumSmallSheet (mol : Molecule) (hLC : LocalCompactness) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M)
    (R : ℝ) (hR : 1≤R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (g f : ContinuumL2) (hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0)
    (κ : ℝ) (hκ : 0<κ) (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    let β := Real.pi-12*η
    0<δ ∧ δ<Real.pi/2 ∧ Real.pi/2<β ∧
    ∃ x₀ B c : ℝ, x₀≤0 ∧ 0≤B ∧ 0<c ∧ ∃ A : ℂ→ℂ,
      IsSheet (fun E=>continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W E) g f)
        A δ β x₀ B c := by
  intro η δ β
  have hη : 0<η := by unfold η;positivity
  have hηb : η≤Real.pi/1000 := min_le_left _ _
  have hδ : 0<δ := by unfold δ;positivity
  have hδ' : δ<Real.pi/2 := by unfold δ;linarith [Real.pi_pos]
  have hβ : Real.pi/2<β := by unfold β;linarith [Real.pi_pos]
  obtain ⟨x₀,B,hB,hx₀,A,hAc,hAd,hAB,hAreal,q,L,Rtail,Ebound,hEb,hL,hFlat,hDomain,hUniform,hOuter⟩ :=
    mol.continuumSmallSheet_scalar hLC hn W Cpot hCpot hW hWkin M hM hMd R hR hN g f hg κ hκ hf
  have hQ (i) : 4*‖mol.position i‖+1≤ R := le_trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
  obtain ⟨ε,C,c,hε,hC,hc,hEdge⟩ := mol.continuumEdge_scalar_bound hLC hn W Cpot hCpot hW hWkin R hR hN hQ M hM hMd
    g f hg κ Rtail Ebound hκ hEb hf
  let x₁ := min x₀ (Real.log ε)
  let B₁ := max B C
  let S : Set ℂ := {z | z.re<x₀ ∧ -(Real.pi+δ)≤z.im ∧ z.im≤β}
  let V := fun n=>continuumSheetBallValue (q n) mol W (zero_lt_one.trans_le hR) hQ g (L n)
  have hx₁ : x₁≤x₀ := min_le_left _ _
  have hB₁ : 0≤B₁ := hB.trans (le_max_left _ _)
  have hExp (z : ℂ) (hz : z.re<x₁) : ‖Complex.exp z‖≤1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    exact (hz.le.trans hx₁).trans hx₀
  refine ⟨hδ,hδ',hβ,x₁,B₁,c,hx₁.trans hx₀,hB₁,hc,A,?_⟩
  constructor
  · exact hAd.mono fun _ hw=>⟨hw.1.trans_le hx₁,hw.2⟩
  · exact hAc.mono fun _ hw=>⟨hw.1.trans_le hx₁,hw.2.1,hw.2.2.le⟩
  · intro w hw hwi hwi'
    exact hAreal w (hw.trans_le hx₁) hwi hwi'
  · intro w hw hwi hwi'
    rw [norm_mul]
    exact (mul_le_mul (hExp w hw) (hAB w (hw.trans_le hx₁) hwi hwi'.le) (norm_nonneg _) zero_le_one).trans (by simp [B₁])
  · intro w hw hwi
    let z : ℂ := ⟨w.re,Real.pi-δ⟩
    have hzre : z.re=w.re := rfl
    have hzim : z.im=Real.pi-δ := rfl
    have hzpos : 0<z.im := by rw [hzim];linarith
    have hzβ : z.im<β := by rw [hzim];unfold β δ;linarith
    have hzw : Complex.exp z=Complex.exp w := by
      rw [continuumSheetExp_decompose z,continuumSheetExp_decompose w,hzre,hzim,hwi]
      rw [show -(Real.pi+δ)= -Real.pi-δ by ring]
      exact continuumEdge_energy_equal (Real.exp w.re) δ
    have hsw : w∈S := ⟨hw.trans_le hx₁,hwi.ge,by rw [hwi];linarith⟩
    have hsz : z∈S := ⟨hw.trans_le hx₁,by rw [hzim];linarith [Real.pi_pos],hzβ.le⟩
    have heε : Real.exp w.re≤ε := by rw [←Real.exp_log hε];exact Real.exp_le_exp.mpr (hw.le.trans (min_le_right _ _))
    have hEst (n : ℕ) :
        ‖continuumMatrixBilinear f (V n z)-continuumMatrixBilinear f (V n w)‖ ≤ C*Real.exp (-c/Real.sqrt (Real.exp z.re)) :=
      hEdge (q n) (L n) (fun j r hr=>hFlat n j r hr.le) z w hzre hzim (by rw [hwi];ring) heε
        (hDomain n hsz) (hDomain n hsw) (hOuter n z hsz) (hOuter n w hsw)
    have hLimZ := hUniform.tendsto_at hsz
    have hLimW := hUniform.tendsto_at hsw
    have hLim : Tendsto (fun n=>‖continuumMatrixBilinear f (V n z)-continuumMatrixBilinear f (V n w)‖) atTop (𝓝 ‖A z-A w‖) :=
      (hLimZ.sub hLimW).norm
    have hAW : ‖A w-A z‖≤C*Real.exp (-c/Real.sqrt (Real.exp w.re)) := by
      rw [norm_sub_rev,←hzre]
      exact le_of_tendsto' hLim hEst
    have hAz := hAreal z (hw.trans_le hx₁) hzpos hzβ
    rw [hzw] at hAz
    rw [←hAz,norm_mul]
    have hRoot : Real.sqrt (Real.exp w.re)=Real.exp (w.re/2) := by
      have he : Real.exp w.re=(Real.exp (w.re/2))^2 := by
        rw [←Real.exp_nat_mul]
        congr 1
        norm_num; ring
      rw [he,Real.sqrt_sq (Real.exp_nonneg _)]
    have hExpRoot : -c/Real.sqrt (Real.exp w.re)= -c*Real.exp (-w.re/2) := by
      rw [hRoot,show -w.re/2= -(w.re/2) by ring,Real.exp_neg,div_eq_mul_inv]
    rw [hExpRoot] at hAW
    exact (mul_le_mul (hExp w hw) hAW (norm_nonneg _) zero_le_one).trans (by
      rw [one_mul];exact mul_le_mul_of_nonneg_right (le_max_right B C) (Real.exp_nonneg _))

end MolecularGround
