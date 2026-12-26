module
public import MolecularGround.Analysis.ContinuumAnnulusTrace
open MeasureTheory Set Filter Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

/-- Start the annular turn chain from an L² weak solution. The
initial zero-angle turn gives a bounded smooth representative on the
first shrunken annulus, with precisely the local elliptic L² loss. -/
theorem continuumAnnulus_initial :
    ∃ c C : ℝ, 0<c ∧ c ≤ 1/16 ∧ 0<C ∧
      ∀ (mol : Molecule) (lo hi ε α : ℝ) (E : ℂ),
      0<lo → 0<hi → 0<ε → ε ≤ 1/16 →
      (∀ y∈continuumAnnulus lo hi,
        (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
        2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖) ≤ 1/(ε*‖y‖)^2) →
      ∀ u₀ : R3→ℂ,
      MemLp u₀ 2 (volume.restrict (continuumAnnulus lo hi)) →
      HasWeakLaplacianIn (continuumAnnulus lo hi) u₀
        (fun x=>mol.continuumPlateauRealCoefficient α E x*u₀ x) →
      ∃ v : ContinuumAnnulusTrace mol α E (continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε)))
          (C*(ε*lo)^(-(3:ℝ)/2)*l2NormOn (continuumAnnulus lo hi) u₀),
        ∀ y∈continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε)),
          ∀ᵐ x, x∈ball y (c*(ε*‖y‖)) → u₀ x=v.value x := by
  obtain ⟨c,C,hc,hc16,hC,hTurn⟩ := continuumPlateau_turn_step
  refine ⟨c,C,hc,hc16,hC,fun mol lo hi ε α E hlo hhi hε hε16 hGeom u₀ hu₀ hw₀=>?_⟩
  let Ω := continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε))
  let s := fun y : R3=>ε*‖y‖
  have hOpen : IsOpen Ω := continuumAnnulus_open _ _
  have hSub (y : R3) (hy : y∈Ω) :
      ball y (s y)⊆continuumAnnulus lo hi :=
    continuumAnnulus_ball_subset lo hi ε hlo hhi hε (by linarith) y hy
  have hGeom' (y : R3) (hy : y∈Ω) :
      0<s y ∧ 0<‖y‖ ∧ s y ≤ ‖y‖/16 ∧
      (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
      2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖) ≤ 1/(s y)^2 := by
    have hny : 0<‖y‖ := (mul_pos hlo (by positivity : 0<1+2*ε)).trans hy.1
    have hs0 : 0<s y := mul_pos hε hny
    have hy0 : y∈continuumAnnulus lo hi := hSub y hy (mem_ball_self hs0)
    have hsY : s y ≤ ‖y‖/16 := by
      change ε*‖y‖ ≤ ‖y‖/16
      linarith [mul_le_mul_of_nonneg_right hε16 hny.le]
    exact ⟨hs0,hny,hsY,(hGeom y hy0).1,(hGeom y hy0).2⟩
  let l := fun x=>mol.continuumPlateauRealCoefficient α E x*u₀ x
  have hlocal (y : R3) (hy : y∈Ω) :=
    mol.continuumPlateau_ball_data (continuumAnnulus lo hi) u₀ y (s y) α E
      (hGeom' y hy).1 (hGeom' y hy).2.1 (hGeom' y hy).2.2.1
      (fun a=>by linarith [(hGeom' y hy).2.2.2.1 a,(hGeom' y hy).2.2.1,norm_nonneg (mol.position a)])
      (hGeom' y hy).2.2.2.2 (hSub y hy) (hu₀.mono_measure (Measure.restrict_mono (hSub y hy) le_rfl)) hw₀
  obtain ⟨G,hGa,hGe,hGb,hV,hP,hW,hVb⟩ := hTurn mol Ω hOpen s α 0 E u₀ l hGeom'
    (fun y hy=>by simp;exact mul_pos hc (hGeom' y hy).1) hlocal
  let v := fun x : R3=>G (Complex.exp (((0:ℝ):ℂ)*Complex.I) • realEmbed x)
  have hB (y : R3) (hy : y∈Ω) :
      C*(s y)^(-(3:ℝ)/2)*l2NormOn (ball y (s y)) u₀
          ≤  C*(ε*lo)^(-(3:ℝ)/2)*l2NormOn (continuumAnnulus lo hi) u₀ := by
    have hy0 : y∈continuumAnnulus lo hi := hSub y hy (mem_ball_self (hGeom' y hy).1)
    have hslo : ε*lo ≤ s y := mul_le_mul_of_nonneg_left hy0.1.le hε.le
    have hPow := Real.rpow_le_rpow_of_nonpos (mul_pos hε hlo) hslo (by norm_num : -(3:ℝ)/2 ≤ 0)
    have hl2 := l2NormOn_mono (hSub y hy) hu₀
    exact mul_le_mul (mul_le_mul_of_nonneg_left hPow hC.le) hl2 (l2NormOn_nonneg _ _) (by positivity)
  let vTrace : ContinuumAnnulusTrace mol α E Ω (C*(ε*lo)^(-(3:ℝ)/2)*l2NormOn (continuumAnnulus lo hi) u₀) :=
    ⟨v,hV,by simpa only [add_zero] using hW,fun y hy=>(hVb y hy).trans (hB y hy)⟩
  refine ⟨vTrace,?_⟩
  intro y hy
  filter_upwards [hGe y hy] with x hx hx'
  change u₀ x=v x
  simpa [v] using hx hx'

end MolecularGround
