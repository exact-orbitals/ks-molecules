module
public import MolecularGround.Analysis.ContinuumSheetBallGlue
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.ContinuumThresholdSheetData.grid_profiles
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) :
    ∃ p : Fin 4 → ContinuumSheetProfile R,
      (∀ j,(p j).a=continuumThresholdGridAngle P.η P.δ j) ∧
      ∀ (j : Fin 4) (e γ : ℝ),0 < e → e ≤ P.κ →
        4*P.η ≤ 2*(p j).a+γ → 2*(p j).a+γ ≤ Real.pi-4*P.η →
        IsUnit ((p j).operator mol W (zero_lt_one.trans_le hR) hQ ((e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I))) := by
  have hOne (j : Fin 4) :
      ∃ p : ContinuumSheetProfile R, p.a=continuumThresholdGridAngle P.η P.δ j ∧
       ∀ e γ : ℝ,0 < e → e ≤ P.κ → 4*P.η ≤ 2*p.a+γ → 2*p.a+γ ≤ Real.pi-4*P.η →
        IsUnit (p.operator mol W (zero_lt_one.trans_le hR) hQ ((e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I))) := by
    let a := continuumThresholdGridAngle P.η P.δ j
    let θ := continuumTurningAngle R P.η P.S₀ P.w a
    obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range P.η P.δ P.hη P.hδ j (Nat.le_of_lt_succ j.isLt)
    obtain ⟨hθ,hτ,hGrid⟩ := P.grid j
    obtain ⟨_,_,hRange,hLeft,hCommon,hTail,hEst⟩ := P.turn a P.S₀ ha ha' le_rfl
    have hRA : R ≤ P.S₀*Real.exp P.w :=
      (by linarith [P.hL] : R ≤ P.L).trans (P.hS₀.trans
        (le_mul_of_one_le_right (by linarith [P.hL,P.hS₀]) (Real.one_le_exp_iff.mpr P.hw.le)))
    have hB (r : ℝ) : |θ r| ≤ 4 := by
      obtain ⟨hh,hh'⟩ := hRange r
      rw [abs_of_nonneg hh]
      linarith [hh',ha',P.hδ',Real.pi_lt_four]
    let p : ContinuumSheetProfile R := ⟨θ,P.S₀*Real.exp P.w,a,4,1,hRA,
      by linarith [P.hη],by linarith [P.hδ',Real.pi_pos],by norm_num,by norm_num,hθ,hRange,hB,hτ,hLeft,hTail⟩
    refine ⟨p,rfl,?_⟩
    intro e γ he heκ hγ hγ'
    exact (hGrid e γ he heκ hγ hγ').1
  choose p hp hp' using hOne
  exact ⟨p,hp,hp'⟩

theorem Molecule.ContinuumThresholdSheetData.grid_profiles_domain
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (p : Fin 4 → ContinuumSheetProfile R)
    (hp : ∀ j,(p j).a=continuumThresholdGridAngle P.η P.δ j)
    (hUnit : ∀ (j : Fin 4) (e γ : ℝ),0 < e → e ≤ P.κ →
        4*P.η ≤ 2*(p j).a+γ → 2*(p j).a+γ ≤ Real.pi-4*P.η →
        IsUnit ((p j).operator mol W (zero_lt_one.trans_le hR) hQ ((e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)))) :
    ∀ z : ℂ, Real.exp z.re ≤ P.κ → -Real.pi-P.δ ≤ z.im → z.im ≤ Real.pi-12*P.η →
      z∈continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ := by
  intro z he hlo hhi
  obtain ⟨j,hj,hj'⟩ := continuumThresholdGridAngle_cover P.η P.δ z.im P.hη P.hδ P.hδ' hlo hhi
  refine ⟨j,?_,?_,?_⟩
  · rw [hp j];linarith [P.hη]
  · rw [hp j];linarith [P.hη]
  · rw [continuumSheetExp_decompose]
    apply hUnit j (Real.exp z.re) z.im (Real.exp_pos _) he <;> rw [hp j] <;> assumption

theorem continuumSheetProfile_enlarged_family {R : ℝ} {ι : Type*}
    (p : ι → ContinuumSheetProfile R) (hR : 0 < R) (L : ℕ→ℝ) (hL : ∀ n,R≤L n) :
    ∃ q : ℕ → ι → ContinuumSheetProfile R,
      (∀ n j,(q n j).a=(p j).a) ∧ (∀ n j r,r≤L n → (q n j).θ r=0) := by
  have hOne (n : ℕ) (j : ι) := continuumSheetProfile_fixed R (L n) (p j).a hR (hL n) (p j).ha (p j).haπ
  choose q hq hFlat using hOne
  exact ⟨q,hq,hFlat⟩

theorem continuumSheetProfile_enlarged_domain {R : ℝ} {ι : Type*}
    (p q : ι → ContinuumSheetProfile R) (ha : ∀ j,(q j).a=(p j).a)
    (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) :
    let hQ : ∀ i,4*‖mol.position i‖+1≤R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    continuumSheetBallDomain p mol W hR hQ ⊆ continuumSheetBallDomain q mol W hR hQ := by
  intro hQ z hz
  obtain ⟨j,hj⟩ := hz
  have hq₀ : 0 < 2*(q j).a+z.im := by rw [ha j]; exact hj.1
  have hq₁ : 2*(q j).a+z.im < Real.pi := by rw [ha j]; exact hj.2.1
  exact ⟨j,((p j).compare_log_ball (q j) mol hLC W Cpot hCpot hW hWkin hR hN g hg z R
    (fun r hr=>((p j).left r hr.le).trans ((q j).left r hr.le).symm) hj hq₀ hq₁).1⟩

end MolecularGround
