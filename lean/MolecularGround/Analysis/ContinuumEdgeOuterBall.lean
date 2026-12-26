module
public import MolecularGround.Analysis.ContinuumEdgeInnerBall
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1400000 in
theorem continuumEdgeOuterBall :
    ∃ K : ℝ,1<K ∧ ∀ mol : Molecule,∃ C : ℝ,0<C ∧
    ∀ (hLC : LocalCompactness) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (_hCpot : 0≤Cpot)
    (_hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (_hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (_hR1 : 1≤R) (hR : 0<R) (_hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (p q : ContinuumSheetProfile R) (z z' : ℂ) (_hre : z.re=z'.re) (_hexp : Complex.exp z=Complex.exp z')
    (α T H : ℝ) (_hα : 0≤α) (_hαπ : α≤Real.pi) (_hT : 0≤T) (_hH : 0≤H)
    (_hpflat : ∀ r∈Ioo (2*R) (K*T),p.θ r=α ∧ r*deriv p.θ r=0)
    (_hqflat : ∀ r∈Ioo (2*R) (K*T),q.θ r=α ∧ r*deriv q.θ r=0)
    (g : ContinuumL2) (_hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0),
    let E := Complex.exp z
    let U := fun p : ContinuumSheetProfile R=>p.solution mol W hR hQ g E
    (∀ r : ℝ,0≤r → r≤K*T → l2NormOn (ball 0 r) (fun x=>U p x-U q x)≤H) →
    p.valid mol W hR hQ z → q.valid mol W hR hQ z' →
    ∀ (b : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (_hFlat : ∀ j r,r<L → (b j).θ r=0),
    z∈continuumSheetBallDomain b mol W hR hQ → z'∈continuumSheetBallDomain b mol W hR hQ →
    let D := 1+Real.sqrt T+Real.sqrt ‖E‖*T
    ∀ᵐ x : R3,‖x‖∈Icc (2*K*R) T →
      ‖continuumSheetBallValue b mol W hR hQ g L z x-continuumSheetBallValue b mol W hR hQ g L z' x‖≤
        C*D^2*Real.exp (C*α*D)*H := by
  obtain ⟨K,hK,hPair⟩ := continuumEdgeBallLocal
  refine ⟨K,hK,fun mol=>?_⟩
  obtain ⟨C,hC,hPair⟩ := hPair mol
  refine ⟨C,hC,?_⟩
  intro hLC W Cpot hCpot hW hWkin R hR1 hR hN hQ p q z z' hre hexp α T H hα hαπ hT hH hpflat hqflat g hg E U hMass hp hq b L hFlat hz hz' D
  let A := Icc (2*K*R) T
  have hKp : 0<K := zero_lt_one.trans hK
  have hA : IsCompact A := isCompact_Icc
  have hLoc (ρ : A) := hPair hLC W Cpot hCpot hW hWkin R hR hN hQ p q z z' hre hexp ρ.1 α
    (by nlinarith only [ρ.property.1,mul_le_mul_of_nonneg_left hR1 (show 0≤2*K by positivity),hKp.le]) hα hαπ
    ((le_div_iff₀ hKp).2 (by nlinarith only [ρ.property.1]))
    (fun r hr=>hpflat r ⟨((le_div_iff₀ hKp).2 (by nlinarith only [ρ.property.1])).trans_lt hr.1,
      hr.2.trans_le (mul_le_mul_of_nonneg_left ρ.property.2 hKp.le)⟩)
    (fun r hr=>hqflat r ⟨((le_div_iff₀ hKp).2 (by nlinarith only [ρ.property.1])).trans_lt hr.1,
      hr.2.trans_le (mul_le_mul_of_nonneg_left ρ.property.2 hKp.le)⟩)
    g hg hp hq b L hFlat hz hz'
  choose l u hlρ hρu hl hu hBound using hLoc
  let O := fun ρ : A=>Ioo (l ρ) (u ρ)
  have hCover : A⊆⋃ ρ,O ρ := by
    intro r hr
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,⟨hlρ ⟨r,hr⟩,hρu ⟨r,hr⟩⟩⟩
  obtain ⟨I,hI⟩ := hA.elim_finite_subcover O (fun _=>isOpen_Ioo) hCover
  have hAll := (I.eventually_all).2 (fun i _=>hBound i)
  have hOut := continuumSheetBallValue_outside b mol W hR hQ g L z hz
  have hOut' := continuumSheetBallValue_outside b mol W hR hQ g L z' hz'
  filter_upwards [hAll,hOut,hOut'] with x hx ho ho' hxA
  by_cases hL : ‖x‖<L
  · obtain ⟨ρ,hρ⟩ := mem_iUnion.mp (hI hxA)
    obtain ⟨hρI,hrU⟩ := mem_iUnion.mp hρ
    have hr' : ‖x‖∈Ioc (l ρ) (u ρ) := ⟨hrU.1,hrU.2.le⟩
    have hρp : 0≤(ρ:ℝ) := (by positivity : 0≤2*K*R).trans ρ.property.1
    have hMass' : l2NormOn (continuumAnnulus (ρ.1/K) (K*ρ.1)) (fun x=>U p x-U q x)≤H := by
      have hsub : continuumAnnulus (ρ.1/K) (K*ρ.1)⊆ball (0:R3) (K*ρ.1) := by
        intro x hx
        simpa [mem_ball,dist_zero_right] using hx.2
      exact (l2NormOn_mono hsub (((Lp.memLp (U p)).sub (Lp.memLp (U q))).restrict _)).trans
        (hMass _ (mul_nonneg hKp.le hρp) (mul_le_mul_of_nonneg_left ρ.property.2 hKp.le))
    let D' := 1+Real.sqrt ρ.1+Real.sqrt ‖E‖*ρ.1
    have hDD : D'≤D := by
      unfold D' D
      exact add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt ρ.property.2)) (mul_le_mul_of_nonneg_left ρ.property.2 (Real.sqrt_nonneg _))
    have hD' : 0≤D' := by unfold D';positivity
    have hD : 0≤D := by unfold D;positivity
    have hC' : C*D'^2*Real.exp (C*α*D')≤C*D^2*Real.exp (C*α*D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD' hDD 2) hC.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDD (mul_nonneg hC.le hα)))
        (Real.exp_nonneg _) (by positivity)
    exact (hx ρ hρI hr' hL).trans (mul_le_mul hC' hMass' (l2NormOn_nonneg _ _) (by positivity))
  · rw [ho (le_of_not_gt hL),ho' (le_of_not_gt hL),sub_self,norm_zero]
    positivity

end MolecularGround
