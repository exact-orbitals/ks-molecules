module
public import MolecularGround.Analysis.ContinuumAnnulusTrace
open MeasureTheory Set Filter Metric
open scoped ContDiff Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

structure ContinuumAnnulusLink (Ω : Set R3) (s : R3 → ℝ) (c δ B : ℝ)
    (u v : R3 → ℂ) (G : ContinuumComplexR3 → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ G (⋃ y : Ω, ball (realEmbed y.1) (c*s y.1))
  agreement : ∀ y∈Ω, ∀ᵐ x, x∈ball y (c*s y)  →  u x=G (realEmbed x)
  turned : v=fun x : R3=>G (Complex.exp ((δ:ℂ)*Complex.I) • realEmbed x)
  bound : ∀ y∈Ω, ∀ z∈ball (realEmbed y) (c*s y), ‖G z‖  ≤  B

/-- Iterate the quantitative molecular plateau turn over nested
annuli, retaining every holomorphic link and the fixed per-turn growth
factor. The initial trace is a bounded smooth local solution. -/
theorem continuumAnnulus_iteration :
    ∃ c D : ℝ, 0<c ∧ c ≤ 1/16 ∧ 1 ≤ D ∧
      ∀ (mol : Molecule) (lo hi ε α δ M : ℝ) (E : ℂ),
      0<lo  →  0<hi  →  0<ε  →  ε ≤ 1/16  →  0 ≤ M  → 
      |δ| ≤ 1  →  8*|δ| < c*ε  → 
      (∀ y∈continuumAnnulus lo hi,
        (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
        2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖) ≤ 1/(ε*‖y‖)^2)  → 
      ∀ u₀ : R3 → ℂ,
      ContDiffOn ℝ ∞ u₀ (continuumAnnulus lo hi)  → 
      HasWeakLaplacianIn (continuumAnnulus lo hi) u₀
        (fun x=>mol.continuumPlateauRealCoefficient α E x*u₀ x)  → 
      (∀ x∈continuumAnnulus lo hi,‖u₀ x‖ ≤ M)  → 
      ∃ (u : ℕ → R3 → ℂ) (G : ℕ → ContinuumComplexR3 → ℂ), u 0=u₀ ∧
        (∀ n, ContDiffOn ℝ ∞ (u n) (continuumAnnulusAt lo hi ε n) ∧
          HasWeakLaplacianIn (continuumAnnulusAt lo hi ε n) (u n)
            (fun x=>mol.continuumPlateauRealCoefficient (α+(n:ℝ)*δ) E x*u n x) ∧
          ∀ x∈continuumAnnulusAt lo hi ε n, ‖u n x‖ ≤ M*D^n) ∧
        ∀ n, ContinuumAnnulusLink (continuumAnnulusAt lo hi ε (n+1))
            (fun y=>ε*‖y‖) c δ (M*D^(n+1)) (u n) (u (n+1)) (G n) := by
  obtain ⟨c,C,hc,hc16,hC,hTurn⟩ := continuumPlateau_turn_step
  let D := max 1 (C*continuumUnitBallNorm)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨c,D,hc,hc16,hD,fun mol lo hi ε α δ M E hlo hhi hε hε16 hM hδ hstep hGeom u₀ hu₀ hw₀ hb₀=>?_⟩
  let Ω := continuumAnnulusAt lo hi ε
  let s := fun y : R3=>ε*‖y‖
  let T := fun n : ℕ=>ContinuumAnnulusTrace mol (α+(n:ℝ)*δ) E (Ω n) (M*D^n)
  have hq : 1 ≤ 1+2*ε := by linarith
  have hΩ0 : Ω 0=continuumAnnulus lo hi := by simp [Ω,continuumAnnulusAt]
  have hsub (n : ℕ) : Ω n⊆continuumAnnulus lo hi := by
    rw [←hΩ0]
    exact continuumAnnulusAt_subset lo hi ε hlo hhi hε (Nat.zero_le n)
  have hOpen (n : ℕ) : IsOpen (Ω n) := continuumAnnulus_open _ _
  let uStart : T 0 := ⟨u₀,by simpa [hΩ0] using hu₀,
    by simpa [hΩ0] using hw₀,by simpa [hΩ0] using hb₀⟩
  have hNext (n : ℕ) (u : T n) :
      ∃ (v : T (n+1)) (G : ContinuumComplexR3 → ℂ),
        ContinuumAnnulusLink (Ω (n+1)) s c δ (M*D^(n+1)) u.value v.value G := by
    have hData (y : R3) (hy : y∈Ω (n+1)) :=
      continuumAnnulusAt_ball_subset lo hi ε hlo hhi hε (by linarith) n y hy
    have hGeom' (y : R3) (hy : y∈Ω (n+1)) :
        0<s y ∧ 0<‖y‖ ∧ s y ≤ ‖y‖/16 ∧
        (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
        2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖) ≤ 1/(s y)^2 := by
      have hy0 : y∈continuumAnnulus lo hi := hsub _ hy
      have hny : 0<‖y‖ := hlo.trans hy0.1
      have hs0 : 0<s y := mul_pos hε hny
      have hsY : s y ≤ ‖y‖/16 := by
        change ε*‖y‖ ≤ ‖y‖/16
        linarith [mul_le_mul_of_nonneg_right hε16 hny.le]
      exact ⟨hs0,hny,hsY,(hGeom y hy0).1,(hGeom y hy0).2⟩
    have hstep' (y : R3) (hy : y∈Ω (n+1)) : |δ| ≤ 1 ∧ 8*|δ| *‖y‖<c*s y := by
      refine ⟨hδ,?_⟩
      have h := mul_lt_mul_of_pos_right hstep (hGeom' y hy).2.1
      simpa [s,mul_assoc] using h
    let l := fun x=>mol.continuumPlateauRealCoefficient (α+(n:ℝ)*δ) E x*u.value x
    have hlocal (y : R3) (hy : y∈Ω (n+1)) :=
      mol.continuumPlateau_ball_data (Ω n) u.value y (s y) (α+(n:ℝ)*δ) E
        (hGeom' y hy).1 (hGeom' y hy).2.1 (hGeom' y hy).2.2.1
        (fun a=>by linarith [(hGeom' y hy).2.2.2.1 a,(hGeom' y hy).2.2.1,norm_nonneg (mol.position a)])
        (hGeom' y hy).2.2.2.2 (hData y hy) (u.memLp_ball (hOpen n) y (s y) (hData y hy)) u.weak
    obtain ⟨G,hGa,hGe,hGb,hV,hP,hW,hVb⟩ := hTurn mol (Ω (n+1)) (hOpen _) s
      (α+(n:ℝ)*δ) δ E u.value l hGeom' hstep' hlocal
    let v := fun x : R3=>G (Complex.exp ((δ:ℂ)*Complex.I) • realEmbed x)
    have hM' : 0 ≤ M*D^n := mul_nonneg hM (pow_nonneg (by linarith) _)
    have hB (y : R3) (hy : y∈Ω (n+1)) :
        C*(s y)^(-(3:ℝ)/2)*l2NormOn (ball y (s y)) u.value ≤ M*D^(n+1) := by
      have hnorm := continuumPlateau_ball_norm_bound y (s y) (hGeom' y hy).1 u.value
        (u.memLp_ball (hOpen n) y (s y) (hData y hy)) (M*D^n) hM'
        (fun x hx=>u.bound x (hData y hy hx))
      calc
        _  ≤  C*((M*D^n)*continuumUnitBallNorm) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hnorm hC.le
        _ = (M*D^n)*(C*continuumUnitBallNorm) := by ring
        _  ≤  (M*D^n)*D := mul_le_mul_of_nonneg_left (le_max_right _ _) hM'
        _ = _ := by rw [pow_succ,mul_assoc]
    have hφ : α+((n+1:ℕ):ℝ)*δ=(α+(n:ℝ)*δ)+δ := by push_cast;ring
    let vNext : T (n+1) := ⟨v,hV,by rw [hφ];exact hW,fun y hy=>(hVb y hy).trans (hB y hy)⟩
    exact ⟨vNext,G,⟨hGa,hGe,rfl,fun y hy z hz=>(hGb y hy z hz).trans (hB y hy)⟩⟩
  classical
  let step := fun n (u : T n)=>Classical.choose (hNext n u)
  let stepG := fun n (u : T n)=>Classical.choose (Classical.choose_spec (hNext n u))
  let U : (n : ℕ) → T n := Nat.rec uStart step
  refine ⟨fun n=>(U n).value,fun n=>stepG n (U n),rfl,?_,?_⟩
  · intro n
    exact ⟨(U n).smooth,(U n).weak,(U n).bound⟩
  · intro n
    exact Classical.choose_spec (Classical.choose_spec (hNext n (U n)))

end MolecularGround
