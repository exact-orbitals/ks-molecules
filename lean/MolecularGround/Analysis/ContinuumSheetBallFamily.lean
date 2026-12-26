module
public import MolecularGround.Analysis.ContinuumSheetBallAgreement
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- Holomorphic local L² fields on all enlarged real balls, with a
single lifted energy domain and exact restriction consistency. -/
theorem Molecule.ContinuumThresholdSheetData.ball_family
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) (L : ℕ → ℝ)
    (hL : ∀ n,R ≤ L n) (hMono : Monotone L) :
    ∃ (p : Fin 4 → ContinuumSheetProfile R) (q : ℕ → Fin 4 → ContinuumSheetProfile R),
      let U := continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ
      let V := fun n=>continuumSheetBallValue (q n) mol W (zero_lt_one.trans_le hR) hQ g (L n)
      IsOpen U ∧
      (∀ z : ℂ,Real.exp z.re≤P.κ → -Real.pi-P.δ≤z.im → z.im≤Real.pi-12*P.η → z∈U) ∧
      (∀ n j,(q n j).a=continuumThresholdGridAngle P.η P.δ j) ∧
      (∀ n j r,r ≤ L n → (q n j).θ r=0) ∧
      (∀ n,U⊆continuumSheetBallDomain (q n) mol W (zero_lt_one.trans_le hR) hQ) ∧
      (∀ n,AnalyticOnNhd ℂ (V n) U) ∧
      ∀ n m,n ≤ m → ∀ z∈U,continuumBallMultiplier (L n) (V m z)=V n z := by
  have hRp := zero_lt_one.trans_le hR
  obtain ⟨p,hp,hUnit⟩ := P.grid_profiles
  obtain ⟨q,hq,hFlat⟩ := continuumSheetProfile_enlarged_family p hRp L hL
  let U := continuumSheetBallDomain p mol W hRp hQ
  have hD (n : ℕ) : U⊆continuumSheetBallDomain (q n) mol W hRp hQ :=
    continuumSheetProfile_enlarged_domain p (q n) (hq n) mol hLC W Cpot hCpot hW hWkin hRp hN g hg
  refine ⟨p,q,continuumSheetBallDomain_open p mol W hRp hQ,P.grid_profiles_domain p hp hUnit,
    fun n j=>(hq n j).trans (hp j),hFlat,hD,?_,?_⟩
  · intro n
    exact (continuumSheetBallValue_analytic (q n) mol hLC W Cpot hCpot hW hWkin hRp hN g hg (L n)
      (fun j r hr=>hFlat n j r hr.le)).mono (hD n)
  · intro n m hnm z hz
    exact continuumSheetBallValue_nested (q n) (q m) mol hLC W Cpot hCpot hW hWkin hRp hN g hg
      (L n) (L m) (hMono hnm) (fun j r hr=>hFlat n j r hr.le) (fun j r hr=>hFlat m j r hr.le) z (hD n hz) (hD m hz)

end MolecularGround
