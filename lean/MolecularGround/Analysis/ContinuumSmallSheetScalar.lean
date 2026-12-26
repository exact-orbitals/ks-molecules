module
public import MolecularGround.Analysis.ContinuumSheetPhysicalAgreement
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1600000 in
theorem Molecule.continuumSmallSheet_scalar (mol : Molecule) (hLC : LocalCompactness) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (M : ℝ) (hM : 0 ≤ M) (hMd : ∀ r,|deriv Real.smoothTransition r| ≤ M)
    (R : ℝ) (hR : 1 ≤ R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g f : ContinuumL2) (hg : ∀ᵐ x : R3,R ≤ ‖x‖ → g x=0) (κ : ℝ) (hκ : 0 < κ)
    (hf : MemLp (fun x : R3=>Real.exp (κ*‖x‖) • f x) 2 volume) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    let β := Real.pi-12*η
    ∃ x₀ B : ℝ, B ≥ 0 ∧ x₀ ≤ 0 ∧ ∃ A : ℂ → ℂ,
      ContinuousOn A {z | z.re < x₀ ∧ -(Real.pi+δ) ≤ z.im ∧ z.im ≤ β} ∧
      DifferentiableOn ℂ A {z | z.re < x₀ ∧ -(Real.pi+δ) < z.im ∧ z.im < β} ∧
      (∀ z : ℂ,z.re < x₀ → -(Real.pi+δ) ≤ z.im → z.im ≤ β → ‖A z‖ ≤ B) ∧
      (∀ z : ℂ,z.re < x₀ → 0 < z.im → z.im < β →
        A z=continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z)) g f) ∧
      ∃ (q : ℕ → Fin 4 → ContinuumSheetProfile R) (L : ℕ → ℝ) (Rtail Ebound : ℝ),
        0 ≤ Ebound ∧ Tendsto L atTop atTop ∧
        (∀ n j r,r ≤ L n → (q n j).θ r=0) ∧
        let hQ : ∀ i,4*‖mol.position i‖+1≤R := fun i=>le_trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
        let S : Set ℂ := {z | z.re < x₀ ∧ -(Real.pi+δ)≤z.im ∧ z.im≤β}
        let V := fun n=>continuumSheetBallValue (q n) mol W (zero_lt_one.trans_le hR) hQ g (L n)
        (∀ n,S⊆continuumSheetBallDomain (q n) mol W (zero_lt_one.trans_le hR) hQ) ∧
        TendstoUniformlyOn (fun n z=>continuumMatrixBilinear f (V n z)) A atTop S ∧
        (∀ n z,z∈S → ∀ᵐ x : R3,Rtail≤‖x‖ → ‖V n z x‖≤Ebound*Real.exp (κ*‖x‖/2)) := by
  intro η δ β
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hRp := zero_lt_one.trans_le hR
  have hQ (i) : 4*‖mol.position i‖+1 ≤ R := le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
  obtain ⟨P,hPη,hPδ⟩ := mol.continuumThresholdSheetData_common hLC hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  obtain ⟨K,C,D,hK,hC,hD,hOuter⟩ := P.ball_outer_global hLC Cpot hCpot hW hWkin hN
  obtain ⟨ε,Ebound,hε,hEb,hEnvelope⟩ := continuumSheetGrowth_exp_envelope K C D ‖g‖ κ
    (zero_lt_one.trans hK).le hC hD.le (norm_nonneg _) hκ
  let R' := max R (2*K*R+1)
  have hRR : R ≤ R' := le_max_left _ _
  have hR' : 1 ≤ R' := hR.trans hRR
  have hRtail : 2*K*R ≤ R' := (show 2*K*R≤2*K*R+1 by linarith).trans (le_max_right R (2*K*R+1))
  have hN' (i) := (hN i).trans hRR
  obtain ⟨P',hP'η,hP'δ⟩ := mol.continuumThresholdSheetData_common hLC hn W Cpot hCpot hW hWkin R' hR' hN' M hM hMd
  obtain ⟨D',hD',hInner⟩ := P'.ball_inner_global (hR:=hR) (hQ:=hQ) hRR hLC Cpot hCpot hW hWkin hN
  let H := P.S₀*K^2*(Real.exp P.w)^2
  let H' := P'.S₀*Real.exp P'.w
  have hSP : 0 < P.S₀ := by linarith [P.hL,P.hS₀]
  have hSP' : 0 < P'.S₀ := by linarith [P'.hL,P'.hS₀]
  have hHp : 0 < H := by unfold H; positivity
  have hH'p : 0 < H' := by unfold H'; positivity
  let e₀ := min 1 (min P.κ (min P'.κ (min ε (min (P.ε₁/H) (P'.ε₁/H')))))
  have he₀ : 0 < e₀ := lt_min zero_lt_one (lt_min P.hκ (lt_min P'.hκ (lt_min hε
    (lt_min (div_pos P.hε₁ hHp) (div_pos P'.hε₁ hH'p)))))
  have he₀₁ : e₀≤1 := min_le_left _ _
  have he₀P : e₀≤P.κ := (min_le_right _ _).trans (min_le_left _ _)
  have he₀P' : e₀≤P'.κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₀ε : e₀≤ε := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he₀H : e₀≤P.ε₁/H := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he₀H' : e₀≤P'.ε₁/H' := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let x₀ := Real.log e₀
  let L := fun n : ℕ=>R+(n:ℝ)+1
  have hL : ∀ n,R≤L n := fun n=>by unfold L;linarith [(Nat.cast_nonneg n : 0≤(n:ℝ))]
  have hLmono : Monotone L := fun m n h=>by unfold L; linarith [show (m:ℝ)≤(n:ℝ) by exact_mod_cast h]
  have hLt : Tendsto L atTop atTop := by unfold L; exact (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hg' : ∀ᵐ x : R3,R < ‖x‖ → g x=0 := by filter_upwards [hg] with x hx hr;exact hx hr.le
  obtain ⟨p,q,hU,hStrip,hq,hFlat,hDomain,hAnalytic,hNested⟩ := P.ball_family hLC Cpot hCpot hW hWkin hN g hg' L hL hLmono
  let U := continuumSheetBallDomain p mol W hRp hQ
  let V := fun n=>continuumSheetBallValue (q n) mol W hRp hQ g (L n)
  let S : Set ℂ := {z | z.re < x₀ ∧ -(Real.pi+δ) ≤ z.im ∧ z.im ≤ β}
  let T : Set ℂ := {z | z.re < x₀ ∧ -(Real.pi+δ) < z.im ∧ z.im < β}
  have hT : IsOpen T := (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hTS : T⊆S := fun _ hz=>⟨hz.1,hz.2.1.le,hz.2.2.le⟩
  have hExp (z : ℂ) (hz : z∈S) : Real.exp z.re≤e₀ := by
    rw [←Real.exp_log he₀]
    exact Real.exp_le_exp.mpr hz.1.le
  have hSU : S⊆U := by
    intro z hz
    apply hStrip z ((hExp z hz).trans he₀P)
    · rw [hPδ]; exact (by linarith [hz.2.1])
    · rw [hPη]; exact hz.2.2
  have hOut (n : ℕ) (z : ℂ) (hz : z∈S) : ∀ᵐ x : R3,R'≤‖x‖ →
      ‖V n z x‖ ≤ Ebound*Real.exp (κ*‖x‖/2) := by
    have hsmall : Real.exp z.re*H≤P.ε₁ := (le_div_iff₀ hHp).1 ((hExp z hz).trans he₀H)
    have h := hOuter (q n) (L n) (fun j r hr=>hFlat n j r hr.le) g hg z (hDomain n (hSU hz))
      ((hExp z hz).trans he₀P) hsmall (by rw [hPδ];linarith [hz.2.1]) (by rw [hPη];exact hz.2.2)
    filter_upwards [h] with x hx hr
    exact (hx (hRtail.trans hr)).trans (hEnvelope _ _ (Real.exp_nonneg _) ((hExp z hz).trans he₀ε) (norm_nonneg _))
  let I := Real.sqrt R'*D'*‖g‖
  have hIn (n : ℕ) (z : ℂ) (hz : z∈S) : ‖continuumBallMultiplier R' (V n z)‖≤I := by
    have hsmall : Real.exp z.re*H'≤P'.ε₁ := (le_div_iff₀ hH'p).1 ((hExp z hz).trans he₀H')
    exact hInner (q n) (L n) (fun j r hr=>hFlat n j r hr.le) g hg z (hDomain n (hSU hz))
      ((hExp z hz).trans he₀P') hsmall (by rw [hP'δ];linarith [hz.2.1]) (by rw [hP'η];exact hz.2.2)
  obtain ⟨A,hAc,hAa,hA,hB⟩ := continuumSheetScalar_analytic_limit V S U hU hSU T hT hTS L hLt f κ Ebound I R'
    hκ hEb hf hAnalytic (fun n m hnm z hz=>hNested n m hnm z (hSU hz)) hOut hIn
  let B := ‖f‖*I+Ebound*(∫ x,Real.exp (κ*‖x‖/2)*‖f x‖)
  have hB₀ : 0≤B := by unfold B I; positivity
  have hx₀ : x₀≤0 := Real.log_nonpos he₀.le he₀₁
  refine ⟨x₀,B,hB₀,hx₀,A,hAc,hAa,fun z hx hlo hhi=>hB z ⟨hx,hlo,hhi⟩,?_,?_⟩
  · intro z hx hz₀ hz₁
    have hzS : z∈S := ⟨hx,by linarith [Real.pi_pos,show 0≤δ by unfold δ;positivity],hz₁.le⟩
    have hzπ : z.im < Real.pi := hz₁.trans (by unfold β;linarith)
    let u := continuumL2FormSolution (continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z)) g
    have ht := continuumMatrix_ball_trunc_tendsto f u L hLt
    have hEq (n : ℕ) : V n z=continuumBallMultiplier (L n) u :=
      continuumSheetBallValue_real_form (q n) mol hLC W Cpot hCpot hW hWkin hRp hN g hg' (L n)
        (fun j r hr=>hFlat n j r hr.le) z hz₀ hzπ (hDomain n (hSU hzS))
    have htz : Tendsto (fun n=>continuumMatrixBilinear f (V n z)) atTop (𝓝 (continuumMatrixBilinear f u)) :=
      ht.congr' (Eventually.of_forall fun n=>congrArg (continuumMatrixBilinear f) (hEq n).symm)
    have hA' : Tendsto (fun n=>continuumMatrixBilinear f (V n z)) atTop (𝓝 (A z)) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hA) ε hε)
      exact ⟨N,fun n hn=>by rw [dist_comm];exact hN n hn z hzS⟩
    exact tendsto_nhds_unique hA' htz
  · exact ⟨q,L,R',Ebound,hEb,hLt,hFlat,fun n z hz=>hDomain n (hSU hz),hA,hOut⟩

end MolecularGround
