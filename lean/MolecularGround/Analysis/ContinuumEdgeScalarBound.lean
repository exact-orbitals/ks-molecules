module
public import MolecularGround.Analysis.ContinuumEdgeScale
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 2400000 in
theorem Molecule.continuumEdge_scalar_bound (mol : Molecule) (hLC : LocalCompactness) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1≤R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M)
    (g f : ContinuumL2) (hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0) (κ Rtail Ebound : ℝ) (hκ : 0<κ) (hEb : 0≤Ebound)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    ∃ ε C c : ℝ,0<ε ∧ 0≤C ∧ 0<c ∧
      ∀ (p : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (_hFlat : ∀ j r,r<L → (p j).θ r=0)
      (z z' : ℂ), z.re=z'.re → z.im=Real.pi-δ → z'.im= -Real.pi-δ →
      Real.exp z.re≤ε →
      z∈continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ →
      z'∈continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ →
      let V := fun z=>continuumSheetBallValue p mol W (zero_lt_one.trans_le hR) hQ g L z
      (∀ᵐ x : R3,Rtail≤‖x‖ → ‖V z x‖≤Ebound*Real.exp (κ*‖x‖/2)) →
      (∀ᵐ x : R3,Rtail≤‖x‖ → ‖V z' x‖≤Ebound*Real.exp (κ*‖x‖/2)) →
      ‖continuumMatrixBilinear f (V z)-continuumMatrixBilinear f (V z')‖≤C*Real.exp (-c/Real.sqrt (Real.exp z.re)) := by
  intro η δ
  obtain ⟨K,hK,hOuter⟩ := continuumEdgeOuterBall
  obtain ⟨Co,hCo,hOuter⟩ := hOuter mol
  let R' := max (max Rtail R) (2*K*R+1)
  have hRR : R≤R' := (le_max_right _ _).trans (le_max_left _ _)
  have hRtail : Rtail≤R' := (le_max_left _ _).trans (le_max_left _ _)
  have hR' : 1≤R' := hR.trans hRR
  have hR'p : 0<R' := zero_lt_one.trans_le hR'
  have hRedge : 2*K*R≤R' := (by linarith : 2*K*R≤2*K*R+1).trans (le_max_right _ _)
  have hN' (i) := (hN i).trans hRR
  have hQ' (i) := (hQ i).trans hRR
  obtain ⟨P,hPη,hPδ⟩ := mol.continuumThresholdSheetData_common hLC hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  obtain ⟨P',hP'η,hP'δ⟩ := mol.continuumThresholdSheetData_common hLC hn W Cpot hCpot hW hWkin R' hR' hN' M hM hMd
  change P.η=η at hPη
  change P.δ=δ at hPδ
  change P'.η=η at hP'η
  change P'.δ=δ at hP'δ
  obtain ⟨L₀,a,C₀,ε₀,hL₀,ha,hC₀,hε₀,hεP,hLocal⟩ :=
    mol.continuumEdge_local hLC hn W Cpot hCpot hW hWkin R hR hN hQ M hM hMd P hPη hPδ
  obtain ⟨L₀',a',C₀',ε₀',hL₀',ha',hC₀',hε₀',hεP',hLocal'⟩ :=
    mol.continuumEdge_local hLC hn W Cpot hCpot hW hWkin R' hR' hN' hQ' M hM hMd P' hP'η hP'δ
  let b := min (P.ε₁/Real.exp P.w) (P'.ε₁/Real.exp P'.w)
  have hb : 0<b := lt_min (div_pos P.hε₁ (Real.exp_pos _)) (div_pos P'.hε₁ (Real.exp_pos _))
  let Smin := P.S₀+P'.S₀+4*L₀+4*L₀'
  have hSmin : 0<Smin := by unfold Smin;linarith [P.hL,P.hS₀,P'.hL,P'.hS₀]
  obtain ⟨ε,hε,hε0,hε0',hScale⟩ := continuumEdgeScale b Smin K R' ε₀ ε₀' hb hSmin hK hR'p hε₀ hε₀'
  obtain ⟨M₁,hM₁,hExp₁⟩ := continuumEdgeMid_exp a b Co (C₀*‖g‖) ha hb.le hCo (by positivity)
  obtain ⟨M₂,hM₂,hExp₂⟩ := continuumEdgeMid_exp a' b 1 (C₀'*‖g‖) ha' hb.le zero_lt_one (by positivity)
  let F := ∫ x : R3,Real.exp (3*κ*‖x‖/4)*‖f x‖
  have hF : 0≤F := integral_nonneg fun _=>by positivity
  let c₀ := min (a/16) (min (a'/16) (κ/4))
  have hc₀ : 0<c₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let C := ‖f‖*M₂+(M₁+2*Ebound)*F
  refine ⟨ε,C,c₀*Real.sqrt b,hε,by unfold C;positivity,by positivity,?_⟩
  intro p L hFlat z z' hre hzim hzim' heε hz hz' V hTail hTail'
  let e := Real.exp z.re
  have he : 0<e := Real.exp_pos _
  obtain ⟨hSmin',hS8,hR'T,hKT,heS,hT⟩ := hScale e he heε
  let S := b/e
  let T := Real.sqrt S
  have hS : 0<S := div_pos hb he
  have hT0 : 0≤T := Real.sqrt_nonneg _
  have hSG : P.S₀≤ S := by unfold Smin at hSmin';linarith [P'.hL,P'.hS₀]
  have hSG' : P'.S₀≤ S := by unfold Smin at hSmin';linarith [P.hL,P.hS₀]
  have hSL : 4*L₀≤ S := by unfold Smin at hSmin';linarith [P.hL,P.hS₀,P'.hL,P'.hS₀]
  have hSL' : 4*L₀'≤ S := by unfold Smin at hSmin';linarith [P.hL,P.hS₀,P'.hL,P'.hS₀]
  have heSP : e*(S*Real.exp P.w)≤P.ε₁ := by
    rw [←mul_assoc,heS]
    exact (le_div_iff₀ (Real.exp_pos _)).1 (min_le_left _ _)
  have heSP' : e*(S*Real.exp P'.w)≤P'.ε₁ := by
    rw [←mul_assoc,heS]
    exact (le_div_iff₀ (Real.exp_pos _)).1 (min_le_right _ _)
  have hEdge := hLocal e S he (heε.trans hε0) hSG hSL heSP
  have hEdge' := hLocal' e S he (heε.trans hε0') hSG' hSL' heSP'
  have hE : Complex.exp z=(e:ℂ)*Complex.exp (((Real.pi-δ:ℝ):ℂ)*Complex.I) := by rw [continuumSheetExp_decompose,hzim]
  have hE' : Complex.exp z'=Complex.exp z := by rw [continuumSheetExp_decompose,←hre,hzim',←continuumEdge_energy_equal e δ,←hE]
  change mol.EdgeLocalBound W R hR hQ (continuumFixedThresholdAngle R η) (continuumTurningAngle R η S P.w (Real.pi/2+δ)) ((e:ℂ)*Complex.exp (((Real.pi-δ:ℝ):ℂ)*Complex.I)) S a C₀ at hEdge
  change mol.EdgeLocalBound W R' hR' hQ' (continuumFixedThresholdAngle R' η) (continuumTurningAngle R' η S P'.w (Real.pi/2+δ)) ((e:ℂ)*Complex.exp (((Real.pi-δ:ℝ):ℂ)*Complex.I)) S a' C₀' at hEdge'
  rw [←hE] at hEdge hEdge'
  have hProf := mol.continuumEdge_base_profiles W R hR hQ P e S a C₀ he hSG g hg
  dsimp only at hProf
  simp only [hPη,hPδ,←hE] at hProf
  obtain ⟨p₀,q₀,hpθ,hqθ,hpa,hqa,hpU,hqU,hMass⟩ := hProf hEdge
  have hg' : ∀ᵐ x : R3,R'≤‖x‖ → g x=0 := by filter_upwards [hg] with x hx hr;exact hx (hRR.trans hr)
  have hProf' := mol.continuumEdge_base_profiles W R' hR' hQ' P' e S a' C₀' he hSG' g hg'
  dsimp only at hProf'
  simp only [hP'η,hP'δ,←hE] at hProf'
  obtain ⟨p₁,q₁,hpθ',hqθ',hpa',hqa',hpU',hqU',hMass'⟩ := hProf' hEdge'
  have hη : 0<η := by unfold η;positivity
  have hδ : 12*η<δ := by unfold δ;linarith
  have hδπ : δ<Real.pi/16 := by rw [←hPδ];exact P.hδ'
  have hαπ : 4*η≤Real.pi := by linarith
  have hpu : p₀.valid mol W (zero_lt_one.trans_le hR) hQ z :=
    ⟨by rw [hpa,hzim];linarith,by rw [hpa,hzim];linarith,hpU⟩
  have hqu : q₀.valid mol W (zero_lt_one.trans_le hR) hQ z' :=
    ⟨by rw [hqa,hzim'];linarith,by rw [hqa,hzim'];linarith,by rw [hE'];exact hqU⟩
  have hpu' : 0<2*p₁.a+z.im ∧ 2*p₁.a+z.im<Real.pi := by rw [hpa',hzim];constructor <;> linarith
  have hqu' : 0<2*q₁.a+z'.im ∧ 2*q₁.a+z'.im<Real.pi := by rw [hqa',hzim'];constructor <;> linarith
  have hInner := mol.continuumEdge_inner_ball hLC W Cpot hCpot hW hWkin R R' hR hRR hR' hN hQ hQ' p₁ q₁ z z'
    hE'.symm g hg hpu'.1 hpu'.2 hqu'.1 hqu'.2 p L hFlat hz hz'
  let H₁ := C₀*(1+S)^2*Real.exp (-a*Real.sqrt (S/2)/2)*‖g‖
  let H₂ := C₀'*(1+S)^2*Real.exp (-a'*Real.sqrt (S/2)/2)*‖g‖
  have hInner' := hInner.trans (hMass' R' hR'p.le hS8)
  have hNormE : ‖Complex.exp z‖=e := Complex.norm_exp _
  have hExp₂' := hExp₂ e S 0 he.le hS.le heS.le (by norm_num) Real.pi_pos.le
  dsimp only at hExp₂'
  have hD₂ : 1≤1+Real.sqrt T+Real.sqrt e*T := by linarith [Real.sqrt_nonneg T,mul_nonneg (Real.sqrt_nonneg e) hT0]
  have hH₂ : H₂≤M₂*Real.exp (-a'*T/16) := by
    apply le_trans _ hExp₂'
    rw [show C₀'*‖g‖*(1+S)^2*Real.exp (-a'*Real.sqrt (S/2)/2)=H₂ by unfold H₂;ring]
    simp only [mul_zero,zero_mul,Real.exp_zero,mul_one]
    exact le_mul_of_one_le_left (by unfold H₂;positivity) (by simpa only [one_mul] using (one_le_pow₀ hD₂ (n:=2)))
  have hPflat (r : ℝ) (hr : r∈Ioo (2*R) (K*T)) : p₀.θ r=4*η ∧ r*deriv p₀.θ r=0 := by
    rw [hpθ]
    exact ⟨continuumFixedRamp_right (by linarith) hr.1.le,
      by change r*deriv (continuumFixedRamp R (2*R) (4*η)) r=0
         rw [continuumFixedRamp_deriv_right (by linarith) hr.1.le,mul_zero]⟩
  have hQflat (r : ℝ) (hr : r∈Ioo (2*R) (K*T)) : q₀.θ r=4*η ∧ r*deriv q₀.θ r=0 := by
    have hrS : r<S := hr.2.trans_le (by nlinarith [hKT])
    have hθ₀ := hPflat r hr
    rw [hpθ] at hθ₀
    rw [hqθ]
    obtain ⟨hval,hder⟩ := continuumTurningAngle_common_slope R η S P.w (Real.pi/2+δ)
      (hqθ ▸ q₀.smooth) r hrS
    exact ⟨hval.symm.trans hθ₀.1,hder.symm.trans hθ₀.2⟩
  have hMass₁ (r : ℝ) (hr : 0≤r) (hrT : r≤K*T) :
      l2NormOn (ball 0 r) (fun x=>p₀.solution mol W (zero_lt_one.trans_le hR) hQ g (Complex.exp z) x-
        q₀.solution mol W (zero_lt_one.trans_le hR) hQ g (Complex.exp z) x)≤H₁ :=
    hMass r hr (by linarith [mul_le_mul_of_nonneg_left hrT (show (0:ℝ)≤8 by norm_num),hKT])
  have hMid := hOuter hLC W Cpot hCpot hW hWkin R hR (zero_lt_one.trans_le hR) hN hQ p₀ q₀ z z' hre hE'.symm
    (4*η) T H₁ (by positivity) hαπ hT0 (by unfold H₁;positivity) hPflat hQflat g hg hMass₁ hpu hqu p L hFlat hz hz'
  have hExp₁' := hExp₁ e S (4*η) he.le hS.le heS.le (by positivity) hαπ
  dsimp only at hExp₁'
  have hMid' : ∀ᵐ x : R3,R'≤‖x‖ → ‖x‖≤T → ‖V z x-V z' x‖≤M₁*Real.exp (-a*T/16) := by
    filter_upwards [hMid] with x hx hr hrT
    have hh := hx ⟨hRedge.trans hr,hrT⟩
    rw [hNormE] at hh
    exact hh.trans (by
      convert hExp₁' using 1
      unfold H₁ T
      ring)
  have hTailT : ∀ᵐ x : R3,T≤‖x‖ → ‖V z x‖≤Ebound*Real.exp (κ*‖x‖/2) := by
    filter_upwards [hTail] with x hx hr;exact hx ((hRtail.trans hR'T).trans hr)
  have hTailT' : ∀ᵐ x : R3,T≤‖x‖ → ‖V z' x‖≤Ebound*Real.exp (κ*‖x‖/2) := by
    filter_upwards [hTail'] with x hx hr;exact hx ((hRtail.trans hR'T).trans hr)
  have hB := continuumEdgePairIntegral f (V z) (V z') κ R' T (M₂*Real.exp (-a'*T/16)) (M₁*Real.exp (-a*T/16)) Ebound
    hκ (by positivity) (by positivity) hEb hR'T hf (hInner'.trans hH₂) hMid' hTailT hTailT'
  have hc₁ : c₀≤a/16 := min_le_left _ _
  have hc₂ : c₀≤a'/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c₀≤κ/4 := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : Real.exp (-a*T/16)≤Real.exp (-c₀*T) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hc₁ hT0])
  have h2 : Real.exp (-a'*T/16)≤Real.exp (-c₀*T) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hc₂ hT0])
  have h3 : Real.exp (-κ*T/4)≤Real.exp (-c₀*T) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hc₃ hT0])
  refine hB.trans ?_
  calc
    _ ≤ ‖f‖*(M₂*Real.exp (-c₀*T))+(M₁*Real.exp (-c₀*T)+2*Ebound*Real.exp (-c₀*T))*F := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM₂) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h1 hM₁) (mul_le_mul_of_nonneg_left h3 (by positivity))) hF)
    _ = C*Real.exp (-c₀*T) := by unfold C;ring
    _ = _ := by rw [show T=Real.sqrt b/Real.sqrt e from hT];congr 2;ring

end MolecularGround
