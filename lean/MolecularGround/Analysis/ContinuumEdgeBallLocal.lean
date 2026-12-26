module
public import MolecularGround.Analysis.ContinuumEdgePairedLens
public import MolecularGround.Analysis.ContinuumSheetOuterLocal
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1600000 in
theorem continuumEdgeBallLocal :
    ∃ K : ℝ,1<K ∧ ∀ mol : Molecule,∃ C : ℝ,0<C ∧
    ∀ (hLC : LocalCompactness) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (_hCpot : 0≤Cpot)
    (_hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (_hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 0<R) (_hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (p q : ContinuumSheetProfile R) (z z' : ℂ) (_re : z.re=z'.re) (_exp : Complex.exp z=Complex.exp z')
    (ρ α : ℝ) (_hρ : K≤ρ) (_hα : 0≤α) (_hαπ : α≤Real.pi) (_hRK : 2*R≤ρ/K)
    (_hpflat : ∀ r∈Ioo (ρ/K) (K*ρ),p.θ r=α ∧ r*deriv p.θ r=0)
    (_hqflat : ∀ r∈Ioo (ρ/K) (K*ρ),q.θ r=α ∧ r*deriv q.θ r=0)
    (g : ContinuumL2) (_hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0),
    p.valid mol W hR hQ z → q.valid mol W hR hQ z' →
    ∀ (b : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (_hFlat : ∀ j r,r<L → (b j).θ r=0),
    z∈continuumSheetBallDomain b mol W hR hQ → z'∈continuumSheetBallDomain b mol W hR hQ →
    let E := Complex.exp z
    let D := 1+Real.sqrt ρ+Real.sqrt ‖E‖*ρ
    let U := fun p : ContinuumSheetProfile R => p.solution mol W hR hQ g E
    ∃ l u : ℝ,l<ρ ∧ ρ<u ∧ ρ/2<l ∧ u<2*ρ ∧
      ∀ᵐ x : R3,‖x‖∈Ioc l u → ‖x‖<L →
      ‖continuumSheetBallValue b mol W hR hQ g L z x-continuumSheetBallValue b mol W hR hQ g L z' x‖≤
        C*D^2*Real.exp (C*α*D)*l2NormOn (continuumAnnulus (ρ/K) (K*ρ)) (fun x=>U p x-U q x) := by
  obtain ⟨K,hK,hPair⟩ := continuumEdgePairedLens
  refine ⟨K,hK,fun mol=>?_⟩
  obtain ⟨C,hC,hPair⟩ := hPair mol
  refine ⟨C,hC,?_⟩
  intro hLC W Cpot hCpot hW hWkin R hR hN hQ p q z z' hre hexp ρ α hρ hα hαπ hRK hpflat hqflat g hg hp hq b L hFlat hz hz' E D U
  let e := Real.exp z.re
  have he : 0<e := Real.exp_pos _
  have heE : (e:ℂ)*Complex.exp ((z.im:ℂ)*Complex.I)=E := (continuumSheetExp_decompose z).symm
  have heE' : (e:ℂ)*Complex.exp ((z'.im:ℂ)*Complex.I)=E := by
    have hh := (continuumSheetExp_decompose z').symm
    rw [←hre,←hexp] at hh
    exact hh
  have hE := heE'.trans heE.symm
  have hpU : IsUnit (p.operator mol W hR hQ ((e:ℂ)*Complex.exp ((z.im:ℂ)*Complex.I))) := heE.symm ▸ hp.2.2
  have hqU : IsUnit (q.operator mol W hR hQ ((e:ℂ)*Complex.exp ((z.im:ℂ)*Complex.I))) := by
    rw [heE,show E=Complex.exp z' from hexp]
    exact hq.2.2
  obtain ⟨p',q',l,u,hpa,hqa,hl,hlρ,hρu,hu,hReal,hpU',hqU',hBound⟩ :=
    hPair hLC W Cpot hCpot hW hWkin R hR hN hQ p q e z.im z'.im ρ α he hp.1 hp.2.1 hq.1 hq.2.1 hE hρ hα hαπ hRK hpflat hqflat g hg hpU hqU
  have hg' : ∀ᵐ x : R3,R<‖x‖ → g x=0 := by filter_upwards [hg] with x hx h;exact hx h.le
  have hEqSource (p : ContinuumSheetProfile R) :
      continuumSlopeWeightedSource p.θ p.smooth p.T p.hT p.slope_bound g=g :=
    continuumSlopeWeightedSource_eq_inner p.θ p.smooth R p.T p.hT p.slope_bound p.left g hg'
  dsimp only at hBound
  rw [hEqSource p',hEqSource q',hEqSource p,hEqSource q,heE] at hBound
  have hAgree := (continuumSheetBallValue_agrees b p' mol hLC W Cpot hCpot hW hWkin hR hN g hg' L hFlat z
    (by rw [hpa];exact hp.1) (by rw [hpa];exact hp.2.1) hz).2
  have hAgree' := (continuumSheetBallValue_agrees b q' mol hLC W Cpot hCpot hW hWkin hR hN g hg' L hFlat z'
    (by rw [hqa];exact hq.1) (by rw [hqa];exact hq.2.1) hz').2
  rw [←hexp] at hAgree'
  let bound := C*D^2*Real.exp (C*α*D)*l2NormOn (continuumAnnulus (ρ/K) (K*ρ)) (fun x=>U p x-U q x)
  let Q := fun x : R3=>‖U p' x-U q' x‖≤bound
  have hMeas : MeasurableSet {p : ContinuumSphere×ℝ | Q (p.2 • (p.1:R3))} := by
    let φ := fun p : ContinuumSphere × ℝ =>p.2 • (p.1:R3)
    have hφ : Measurable φ := measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
    exact measurableSet_le ((((Lp.stronglyMeasurable (U p')).measurable.comp hφ).sub
      ((Lp.stronglyMeasurable (U q')).measurable.comp hφ)).norm) measurable_const
  have hBack := continuumLens_ae_cartesian_restrict Q (Ioc l u) measurableSet_Ioc
    (fun r hr=> ((by have h := (zero_lt_one.trans hK).trans_le hρ; linarith : 0<l)).trans hr.1) hMeas hBound
  refine ⟨l,u,hlρ,hρu,hl,hu,?_⟩
  filter_upwards [hBack,hAgree,hAgree'] with x hx h1 h2 hxI hxL
  obtain ⟨h0,h0'⟩ := hReal ‖x‖ ⟨hxI.1.le,hxI.2⟩
  rw [h1 hxL h0,h2 hxL h0']
  exact hx hxI

end MolecularGround
