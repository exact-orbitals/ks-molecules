module
public import MolecularGround.Analysis.ContinuumFixedThresholdEstimate
public import MolecularGround.Analysis.ContinuumThresholdComparisonFamily
public import MolecularGround.Analysis.ContinuumThresholdUniformEstimate
public import MolecularGround.Analysis.ContinuumFredholmInjective
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumEnergy_modulus (ρ α : ℝ) (hρ : 0≤ρ) :
    ‖(ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)‖=ρ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ,Complex.norm_exp]
  simp [Complex.mul_re]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first fixed Coulomb contour has a true uniformly bounded threshold
inverse in the weighted-source-to-X norm on the narrower energy sector.
No limiting zero eigenstate or contour unique continuation is assumed. -/
theorem Molecule.continuumFirstContour_threshold_common (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1≤R) (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    ∃ L μ C κ K, 0<η ∧ 12*η<δ ∧ δ<Real.pi/16 ∧ 2*R<L ∧ 0<C ∧ 0<κ ∧ κ≤1 ∧ 0<K ∧
      ContDiff ℝ ∞ μ ∧ (∀ r,0≤μ r) ∧ (∀ r≥0,Real.exp (μ r)≤1+r) ∧
      (∀ r≥0,r*Real.exp (-μ r)≤2*L) ∧
      let θ := continuumFixedThresholdAngle R η
      let J := continuumPhysicalH1Jet
      ∃ hθ : ContDiff ℝ ∞ θ, ∃ hτ : ∀ r,|r*deriv θ r|≤1,
      (∀ r,|θ r|≤1) ∧ (∀ r≤R,θ r=0) ∧ (∀ r≥2*R,θ r=4*η) ∧
      let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
      let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      (∀ (ν : ℝ→ℝ), (ν=(fun _=>0) ∨ ν=μ) → ∀ (ρ α : ℝ), 0≤ρ → ρ≤1 →
        4*η≤8*η+α → 8*η+α≤Real.pi-4*η →
        ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume),
        ContinuumWeakEquation J (T ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)))
          (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
        Integrable (continuumWeightedKineticDensity J ν v) ∧
        Integrable (continuumWeightedMassDensity J ν ρ v) ∧
        continuumWeightedXNorm J ν ρ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)) ∧
      ∀ (ρ α : ℝ), 0<ρ → ρ≤κ → 4*η≤8*η+α → 8*η+α≤Real.pi-4*η →
        let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
        IsUnit (T E) ∧ ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumRadiusMass s) 2 volume),
          ContinuumWeakEquation J (T E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
          continuumWeightedXNorm J (fun _=>0) ρ v≤K*‖hS.toLp _‖ := by
  intro η δ
  obtain ⟨L,μ,C,hη,hδ,hδ',hL,hC,hμ,hμp,hGrow,hTail,hθ,hτ,hθB,hFlat,hPlateau,hEst⟩ :=
    mol.continuumFixedThresholdEstimate_common hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  let θ := continuumFixedThresholdAngle R η
  let J := continuumPhysicalH1Jet
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hQ (a : Fin mol.numNuclei) : 4*‖mol.position a‖+1≤R := le_trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
  let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR0 (by norm_num) hQ hτ
  let U : Set ℂ := {E | ∃ ρ α : ℝ,0≤ρ ∧ 4*η≤8*η+α ∧ 8*η+α≤Real.pi-4*η ∧ E=(ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)}
  let t := fun n : ℕ=>((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have ht1 (n : ℕ) : t n≤1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : 0≤(n:ℝ))] : 1≤(n:ℝ)+1)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa [t,Function.comp_def,Nat.cast_add] using tendsto_inv_atTop_nhds_zero_nat.comp
      (strictMono_nat_of_lt_succ (by intro n;omega) : StrictMono (fun n : ℕ=>n+1)).tendsto_atTop
  have hReal (r : ℝ) (hr : r<R) : θ r=0 ∧ r*deriv θ r=0 := by
    have hd := continuumDeriv_flat_left θ hθ R 0 r hFlat hr.le
    have h0 : θ r=0 := hFlat r hr.le
    rw [h0,hd,mul_zero]
    exact ⟨rfl,rfl⟩
  have hEnergy (E F : ℂ) (v y : ContinuumPhysicalH1) (s g : R3→ℂ)
      (hv : ContinuumWeakEquation J (T E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s)
      (hy : ContinuumWeakEquation J (T F) (fun x=>continuumPhysicalSlope θ ‖x‖) y g) :
      continuumBilinearIntegral (J none v) (fun x=>continuumPhysicalSlope θ ‖x‖) g =
        continuumBilinearIntegral (J none y) (fun x=>continuumPhysicalSlope θ ‖x‖) s+
          (E-F)*continuumBilinearIntegral (J none v) (fun x=>continuumPhysicalSlope θ ‖x‖) (J none y) :=
    continuumThresholdEnergyPhysical J W mol hW continuumPhysicalH1Gradient continuumPhysicalH1Representative
      θ (fun r=>r*deriv θ r) hθ.continuous.measurable (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable))
      E F R 1 hR0 (by norm_num) hQ hτ hReal v y s g hv hy
  have hComparison := mol.continuumThresholdComparisonFamily hLC hn W Cpot hCpot hW hWkin θ hθ R (2*R) (1/4) 1 (4*η)
    hR (by linarith) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by linarith)
    hN hFlat hPlateau hθB hτ t ht ht0 μ hμ hμp L C (2*L) (by linarith) hC (by linarith) hGrow hTail
  have hComp := hComparison (by
    intro ν hν n v g hS hv
    have he : (t n:ℂ)*Complex.exp (((Real.pi/2:ℝ):ℂ)*Complex.I)=(t n:ℂ)*Complex.I := by simp [Complex.exp_mul_I]
    have h := hEst ν hν (t n) (Real.pi/2) (ht n).le (ht1 n) (by linarith [Real.pi_pos]) (by linarith) v g hS
    rw [he] at h
    exact h hv)
  have hEqS (s : R3→ℂ) : continuumWeightedSourceRight (fun _=>0) s=continuumRadiusMass s := by
    funext x
    unfold continuumWeightedSourceRight continuumRadiusMass
    rw [Real.exp_zero,mul_one]
  have hBasic (E : ℂ) (hEU : E∈U) (hE : ‖E‖≤1) (v : ContinuumPhysicalH1) (s : R3→ℂ)
      (hS : MemLp (continuumRadiusMass s) 2 volume)
      (hv : ContinuumWeakEquation J (T E) (fun x=>continuumPhysicalSlope θ ‖x‖) v s) :
      Integrable (continuumWeightedMassDensity J (fun _=>0) ‖E‖ v) ∧
      continuumWeightedXNorm J (fun _=>0) ‖E‖ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖) := by
    obtain ⟨ρ,α,hρ,hα,hα',rfl⟩ := hEU
    rw [continuumEnergy_modulus ρ α hρ] at hE ⊢
    let hs : MemLp (continuumWeightedSourceRight (fun _=>0) s) 2 volume := (hEqS s).symm ▸ hS
    have h := hEst (fun _=>0) (Or.inl rfl) ρ α hρ hE hα hα' v s hs hv
    refine ⟨h.2.1,?_⟩
    have hh := h.2.2
    rw [Lp.norm_toLp] at hh ⊢
    rwa [hEqS s] at hh
  obtain ⟨κ,K,hκ,hK,hBound⟩ := continuumThresholdUniformEstimate hLC J continuumPhysicalH1Gradient T U θ hθ R hR hτ hFlat
    L C hC hBasic t ht hComp hEnergy
  refine ⟨L,μ,C,min κ 1,K,hη,hδ,hδ',hL,hC,lt_min hκ zero_lt_one,min_le_right _ _,hK,hμ,hμp,hGrow,hTail,hθ,hτ,hθB,hFlat,hPlateau,hEst,?_⟩
  intro ρ α hρ hρκ hα hα' E
  have hEU : E∈U := ⟨ρ,α,hρ.le,hα,hα',rfl⟩
  have hEκ : ‖E‖≤κ := by unfold E;rw [continuumEnergy_modulus ρ α hρ.le];exact hρκ.trans (min_le_left _ _)
  have hE1 : ‖E‖≤1 := by unfold E;rw [continuumEnergy_modulus ρ α hρ.le];exact hρκ.trans (min_le_right _ _)
  have hB v s hS hv := hBound E hEU hEκ v s hS hv
  have hInj : Function.Injective (T E) := by
    intro v w hvw
    apply sub_eq_zero.mp
    let z := v-w
    have hz : T E z=0 := by unfold z;rw [map_sub,hvw,sub_self]
    have heS : continuumRadiusMass (fun _=>0)=(0:R3→ℝ) := by
      funext x
      unfold continuumRadiusMass
      simp
    have hS : MemLp (continuumRadiusMass (fun _=>0)) 2 volume := by
      rw [heS]
      exact MemLp.zero
    have hzEq : ContinuumWeakEquation J (T E) (fun x=>continuumPhysicalSlope θ ‖x‖) z (fun _=>0) := by
      intro u;rw [hz,inner_zero_right];simp
    have hZero := hB z (fun _=>0) hS hzEq
    have hNorm : ‖hS.toLp _‖=0 := by rw [Lp.norm_toLp,heS,eLpNorm_zero,ENNReal.toReal_zero]
    rw [hNorm,mul_zero] at hZero
    have hMI := (hBasic E hEU hE1 z (fun _=>0) hS hzEq).1
    have hComponents := continuumThresholdBaseNorm_components J continuumPhysicalH1Gradient ‖E‖ (norm_nonneg _) z hMI
    have hX0 : continuumWeightedXNorm J (fun _=>0) ‖E‖ z=0 := le_antisymm hZero (Real.sqrt_nonneg _)
    have h := hComponents.2
    rw [hX0,zero_pow (by norm_num : (2:ℕ)≠0)] at h
    have hsum : 0≤∑ i : Fin 3,‖J (some i) z‖^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hMass : 0≤∫ x,‖J none z x‖^2/‖x‖ := integral_nonneg fun _=>by positivity
    have he : 0<‖E‖ := by unfold E;rw [continuumEnergy_modulus ρ α hρ.le];exact hρ
    have hsq : ‖E‖*‖J none z‖^2≤0 := by linarith only [h,hsum,hMass]
    have hs : ‖J none z‖^2≤0 := by
      by_contra hh
      exact (not_lt_of_ge hsq) (mul_pos he (lt_of_not_ge hh))
    have hJ : J none z=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
    change z=0
    apply continuumPhysicalH1Jet_injective
    rw [map_zero]
    exact hJ
  obtain ⟨Q,Kc,hQunit,hKc,hU⟩ := mol.continuumFredholmPhysical_decomposition hLC W Cpot hCpot hW hWkin θ hθ
    R (2*R) (4*η) α ρ 1 zero_le_one hR0 (by linarith) hρ hQ hFlat hPlateau hτ (by linarith) (by linarith)
  refine ⟨continuum_preconditioned_injective_isUnit (T E) Q Kc hQunit hKc hU hInj,?_⟩
  intro v s hS hv
  have h := hB v s hS hv
  unfold E at h
  rwa [continuumEnergy_modulus ρ α hρ.le] at h

end MolecularGround
