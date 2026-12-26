module
public import MolecularGround.Analysis.ContinuumEdgeInverse
public import MolecularGround.Analysis.ContinuumMovingContourBound
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumTurningAngle_common_slope (R η S W a : ℝ)
    ( _hθ : ContDiff ℝ ∞ (continuumTurningAngle R η S W a))
    (r : ℝ) (hr : r<S) :
    continuumFixedThresholdAngle R η r=continuumTurningAngle R η S W a r ∧
    r*deriv (continuumFixedThresholdAngle R η) r=r*deriv (continuumTurningAngle R η S W a) r := by
  have h : continuumTurningAngle R η S W a =ᶠ[𝓝 r] continuumFixedThresholdAngle R η := by
    filter_upwards [gt_mem_nhds hr] with t ht
    exact continuumTurningAngle_flat R η S W a t ht.le
  exact ⟨(continuumTurningAngle_flat R η S W a r hr.le).symm,by exact congrArg (fun x=>r*x) h.deriv_eq.symm⟩

theorem continuumEdge_energy_equal (e δ : ℝ) :
    (e:ℂ)*Complex.exp (((Real.pi-δ:ℝ):ℂ)*Complex.I)=
      (e:ℂ)*Complex.exp (((-Real.pi-δ:ℝ):ℂ)*Complex.I) := by
  congr 1
  have h : (((Real.pi-δ:ℝ):ℂ)*Complex.I)=
      ((-Real.pi-δ:ℝ):ℂ)*Complex.I+2*Real.pi*Complex.I := by push_cast;ring
  rw [h,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

def Molecule.continuumContourOperator_one (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ) (R : ℝ) (hR : 1≤R)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|r*deriv θ r|≤1) :
    ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1 :=
  mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ

def Molecule.EdgeLocalBound (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (R : ℝ) (hR : 1≤R) (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (θ θ' : ℝ→ℝ) (E : ℂ) (S a C : ℝ) : Prop :=
  ∃ (hθ : ContDiff ℝ ∞ θ) (hτ : ∀ r,|r*deriv θ r|≤1)
    (hθ' : ContDiff ℝ ∞ θ') (hτ' : ∀ r,|r*deriv θ' r|≤1),
  let A := mol.continuumContourOperator_one W θ hθ E R hR hQ hτ
  let B := mol.continuumContourOperator_one W θ' hθ' E R hR hQ hτ'
  IsUnit A ∧ IsUnit B ∧
  ∀ (g : R3→ℂ) (hg : MemLp g 2 volume) (_ : ∀ x∉ball (0:R3) R,g x=0),
  ∀ v v' : ContinuumPhysicalH1,
  ContinuumWeakEquation continuumPhysicalH1Jet A (fun x=>continuumPhysicalSlope θ ‖x‖) v g →
  ContinuumWeakEquation continuumPhysicalH1Jet B (fun x=>continuumPhysicalSlope θ' ‖x‖) v' g →
  ∀ r : ℝ,0≤r → 8*r≤ S →
  l2NormOn (ball 0 r) (continuumPhysicalH1Jet none (v-v'))≤
    C*(1+S)^2*Real.exp (-a*Real.sqrt (S/2)/2)*‖hg.toLp _‖

set_option maxHeartbeats 2000000 in
theorem Molecule.continuumEdge_local (mol : Molecule) (hLC : LocalCompactness) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1≤ R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    ∀ (P : mol.ContinuumThresholdSheetData W R hR hQ),P.η=η → P.δ=δ →
    ∃ L a C κ : ℝ, 2*R<L ∧ 0<a ∧ 0<C ∧ 0<κ ∧ κ≤ P.κ ∧
      ∀ e S : ℝ,0<e → e≤κ → P.S₀≤ S → 4*L≤ S → e*(S*Real.exp P.w)≤ P.ε₁ →
      let θ := continuumFixedThresholdAngle R η
      let θ' := continuumTurningAngle R η S P.w (Real.pi/2+δ)
      let E := (e:ℂ)*Complex.exp (((Real.pi-δ:ℝ):ℂ)*Complex.I)
      mol.EdgeLocalBound W R hR hQ θ θ' E S a C := by
  intro η δ P hη hδ
  have hStretch0 := mol.continuumFirstContour_stretched hLC hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  dsimp only at hStretch0
  obtain ⟨L,a,D,κ,hL,ha,hD,hκ,hκ1,hθ,hτ,hStretch⟩ := hStretch0
  have hFirst0 := mol.continuumFirstContour_threshold_common hLC hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  dsimp only at hFirst0
  obtain ⟨L',μ,C',κ',K,hηp,hδη,hδπ,hL',hC',hκ',hκ1',hK,hμ,hμp,hGrow,hTail,hθ₁,hτ₁,hθB,hFlat,hPlateau,hEst,hFirst⟩ := hFirst0
  obtain ⟨D',hD',hMoving⟩ := P.moving_bound hLC Cpot hCpot hW hWkin hN
  let Dν := a*(2*M+1/2)
  let C := 1+4*M*(2+Dν)*D*(K*Real.sqrt R+D')
  refine ⟨L,a,C,min κ (min κ' P.κ),hL,ha,by unfold C Dν;positivity,
    lt_min hκ (lt_min hκ' P.hκ),le_trans (min_le_right _ _) (min_le_right _ _),?_⟩
  intro e S he heκ hS₀ hLS heS θ θ' E
  have hγ₁ : 4*η≤8*η+(Real.pi-δ) := by change 4*η≤8*η+(Real.pi-24*η);linarith [Real.pi_pos,hδπ]
  have hγ₂ : 8*η+(Real.pi-δ)≤ Real.pi-4*η := by linarith [hδη]
  have hγ₁' : 4*P.η≤2*continuumThresholdGridAngle P.η P.δ (3:Fin 4)+(-Real.pi-δ) := by
    rw [show (↑(3:Fin 4):ℕ)=3 by rfl,continuumThresholdGridAngle_last,hη,hδ]
    linarith
  have hγ₂' : 2*continuumThresholdGridAngle P.η P.δ (3:Fin 4)+(-Real.pi-δ)≤ Real.pi-4*P.η := by
    rw [show (↑(3:Fin 4):ℕ)=3 by rfl,continuumThresholdGridAngle_last,hη,hδ]
    linarith
  have heκ₀ := heκ.trans (min_le_left _ _)
  have heκ₁ := heκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heκ₂ := heκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hA,hAest⟩ := hStretch e (Real.pi-δ) he heκ₀ hγ₁ hγ₂
  have hMove := hMoving (3:Fin 4) S e (-Real.pi-δ) hS₀ he heκ₂ heS hγ₁' hγ₂'
  have hAngle : continuumThresholdGridAngle P.η P.δ (3:Fin 4)=Real.pi/2+δ := by
    rw [show (↑(3:Fin 4):ℕ)=3 by rfl,continuumThresholdGridAngle_last,hδ]
  -- The two expressions for the energy at the endpoint agree.
  dsimp only at hMove
  simp only [hAngle,←continuumEdge_energy_equal e δ] at hMove
  simp only [hη] at hMove
  obtain ⟨hθ',hτ',hB,hBsol⟩ := hMove
  unfold Molecule.EdgeLocalBound Molecule.continuumContourOperator_one
  refine ⟨hθ,hτ,hθ',hτ',hA,hB,?_⟩
  intro g hg hg0 v v' hv hv' r hr hrS
  let A := mol.continuumContourOperator_one W θ hθ E R hR hQ hτ
  let B := mol.continuumContourOperator_one W θ' hθ' E R hR hQ hτ'
  have hSpos : 0<S := by linarith
  have hLpos : 0<L := by linarith
  have hθm := hθ.continuous.measurable
  have hτm : Measurable (fun r=>r*deriv θ r) := measurable_id.mul (hθ.continuous_deriv (by simp)).measurable
  have hθm' := hθ'.continuous.measurable
  have hτm' : Measurable (fun r=>r*deriv θ' r) := measurable_id.mul (hθ'.continuous_deriv (by simp)).measurable
  let ν := continuumStretchedLogWeight L a
  have hCommon : ∀ r<S,θ r=θ' r ∧ r*deriv θ r=r*deriv θ' r := fun r hr=>continuumTurningAngle_common_slope R η S P.w (Real.pi/2+δ) hθ' r hr
  have hInv := continuumContour_solve_weighted A hA θ hθ 1 (by norm_num) hτ ν e D hAest
  obtain ⟨hg₀,hg₀B⟩ := continuumThresholdCompactSource_norm g (fun _=>0) R (by linarith) hg continuous_const hg0 (by simp)
  let hg₁ : MemLp (continuumRadiusMass g) 2 volume := continuumWeightedSourceRight_zero g ▸ hg₀
  have hg₁B : ‖hg₁.toLp _‖≤ Real.sqrt R*‖hg.toLp _‖ := by
    rw [Lp.norm_toLp] at hg₀B ⊢
    rw [←continuumWeightedSourceRight_zero g] 
    exact hg₀B
  obtain ⟨hK0,hM0,_⟩ := hEst (fun _=>0) (Or.inl rfl) e (Real.pi-δ) he.le (heκ₁.trans hκ1') hγ₁ hγ₂ v g hg₀ hv
  have hXv := (hFirst e (Real.pi-δ) he heκ₁ hγ₁ hγ₂).2 v g hg₁ hv
  obtain ⟨y,hy,hyK,hyM,hyX⟩ := hBsol g hg (fun x hx=>hg0 x (fun h=>hx (ball_subset_ball (by linarith [P.hL]) h)))
  have hEq := continuumContour_weak_unique B hB _ _ v' y hv' hy
  rw [←hEq] at hyK hyM hyX
  obtain ⟨hKz,hMz,hXz⟩ := continuumCutoffDifferenceNorm e he.le v v' hM0 hyM
  have hXzB : continuumWeightedXNorm continuumPhysicalH1Jet (fun _=>0) e (v-v')≤
      2*(K*Real.sqrt R+D')*‖hg.toLp _‖ := by
    have h1 := hXv.trans (mul_le_mul_of_nonneg_left hg₁B hK.le)
    have hh := add_le_add h1 hyX
    exact hXz.trans (by nlinarith only [hh])
  obtain ⟨hφ,hφB,hφD,hφcut,hφleft,hφsupp,hφder⟩ := continuumEdgeCutoff_properties S M R hSpos hM hMd (by linarith)
  have hνB (r : ℝ) (hr : S/2≤r) (_ : r≤3*S/4) : |deriv ν r|≤Dν := by
    have hrL : L≤r := by linarith
    have hsqrt : 1≤ Real.sqrt r := by rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt (by linarith)
    exact (le_mul_of_one_le_right (abs_nonneg _) hsqrt).trans (continuumStretchedLogWeight_deriv_bound hLpos ha.le hM hMd hrL)
  have hLocal := mol.continuumCutoffLocalComparison W hW θ (fun r=>r*deriv θ r) θ' (fun r=>r*deriv θ' r)
    hθm hτm hθm' hτm' E R 1 1 S (by linarith) (by norm_num) (by norm_num) hQ hτ hτ' hCommon
    (continuumEdgeCutoff S) hφ hφB hφD hφcut L a r (S/2) (3*S/4) (4*M/S) Dν D e hLpos ha.le hr
    (by linarith) (by linarith) (by linarith) (by positivity) (by unfold Dν;positivity) hD.le he.le
    (fun x hx=>hφleft x (by linarith)) hφsupp (fun x _ _=>hφder x) hνB v v' g hv hv' hKz hMz hInv
  have hS1 : 1≤ S := by linarith
  have hRoot1 : Real.sqrt (3*S/4)≤1+S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg S]
  have hRoot2 : Real.sqrt r≤1+S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hr]
    nlinarith [sq_nonneg S]
  have hCoef : (4*M/S/2*(2*Real.sqrt (3*S/4)+Dν*(3*S/4))*D*Real.sqrt r)*2*(K*Real.sqrt R+D')≤C*(1+S)^2 := by
    have hh : 4*M/S/2≤2*M := by
      rw [div_div,show S*2=2*S by ring]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hM (sub_nonneg.mpr hS1)]
    have hDν : 0≤Dν := by unfold Dν;positivity
    have hh' : 2*Real.sqrt (3*S/4)+Dν*(3*S/4)≤(2+Dν)*(1+S) := by
      nlinarith [mul_nonneg hDν (show 0≤1+S-3*S/4 by linarith)]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hh hh' (by positivity) (by positivity)) hD.le) hRoot2 (Real.sqrt_nonneg _) (by positivity)
    have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ)≤2)) (show 0≤K*Real.sqrt R+D' by positivity)
    unfold C
    nlinarith only [hm',sq_nonneg (1+S),show 2*M*((2+Dν)*(1+S))*D*(1+S)*2*(K*Real.sqrt R+D')=
      4*M*(2+Dν)*D*(K*Real.sqrt R+D')*(1+S)^2 by ring]
  refine hLocal.trans ?_
  have hI := mul_le_mul_of_nonneg_left hXzB (show 0≤(4*M/S/2*(2*Real.sqrt (3*S/4)+Dν*(3*S/4))*D*Real.sqrt r)*Real.exp (-a*Real.sqrt (S/2)/2) by positivity)
  exact hI.trans (by
    calc
      _ = ((4*M/S/2*(2*Real.sqrt (3*S/4)+Dν*(3*S/4))*D*Real.sqrt r)*2*(K*Real.sqrt R+D'))*
        Real.exp (-a*Real.sqrt (S/2)/2)*‖hg.toLp _‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Real.exp_nonneg _)) (norm_nonneg _))

end MolecularGround
