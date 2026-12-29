module

public import MolecularGround.Fractional.TrimerActualProjectedSmooth
public import MolecularGround.Fractional.TrimerPhysicalSignedResidual
public import MolecularGround.Fractional.TrimerSignedProjectionDecay
public import MolecularGround.Fractional.TrimerSignedTraceComparison

/-! The exterior signed comparison uses the actual projected carrier,
with regularity, source, and decay produced from the same physical states. -/

open Filter MeasureTheory Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Signed error and its scaled drift on any outer comparison cap. The
physical matching-sphere trace, reference residual, and barrier stay explicit. -/
theorem equilateralPhysicalSigned_trace_to_gauge :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧
      ∀ D ≥ D₀, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ {neutral : State g.molecule 3} {ion : State g.molecule 2},
      neutral.IsGround → ion.IsGround →
      ∀ {κ R M₀ A ε M B : ℝ}, 0 < κ →
      κ ^ 2 / 2 = ion.energy - neutral.energy →
      24 * D + 1548 ≤ R → 0 ≤ M₀ → 0 ≤ A → 0 ≤ ε → 0 ≤ M →
      ∀ {b ρ q : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        neutral ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf neutral.spinor →
      let p := κ⁻¹ - 1
      let V := fun x : R3 => ion.energy - neutral.energy - 1 / ‖x‖
      let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
      ∀ c : Fin 3 → ℝ,
      let b₀ := fun x : R3 => ∑ i, c i * radialSiteWeight κ p ‖x - g.position i‖
      (∀ᵐ x, R < ‖x‖ → Real.sqrt (ρ x) ≤ M₀ * S x) →
      (∀ x, R < ‖x‖ → 0 < V x) →
      (∀ x, R < ‖x‖ → |Δ b₀ x - 2 * V x * b₀ x| ≤ 2 * (A * D * S x / ‖x‖ ^ 2)) →
      ContinuousOn q {x | R ≤ ‖x‖} → ContDiffOn ℝ ∞ q {x | R < ‖x‖} →
      (∀ x, R ≤ ‖x‖ → 0 ≤ q x) →
      (∀ x, R < ‖x‖ → Δ q x ≤ 2 * (V x * q x - (2 * C * M₀ + A) * D * S x / ‖x‖ ^ 2)) →
      (∀ x, ‖x‖ = R → |b x - b₀ x| ≤ ε * S x) →
      (∀ x, ‖x‖ = R → ε * S x ≤ q x) →
      ∀ {Ω : Set R3}, IsOpen Ω → Ω ⊆ {x | R < ‖x‖} →
      let w := fun x : R3 => carrierWeight κ p ‖x‖
      (∀ x ∈ Ω, q x / w x ≤ ε * M ∧ S x / w x ≤ B) →
      let E := fun x : R3 => (b x - b₀ x) / w x
      ContDiffOn ℝ ∞ E Ω ∧ (∀ x ∈ Ω, |E x| ≤ ε * M) ∧
      ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤
        2 * (2 * C * M₀ + A) * B / D + |p * (p + 1)| * (ε * M) / D ^ 2 := by
  obtain ⟨D₀,C,hD₀,hC,hRes⟩ := equilateralProjected_residual_difference
  refine ⟨D₀,C,hD₀,hC,?_⟩
  intro D hD g hNuc neutral ion hn hi κ R M₀ A ε M B hκ hI hR hM₀ hA hε hM b ρ q hb
    hbe hρc hρ p V S c b₀ hNorm hV hRef hq hqs hqP hSuper hTrace hTraceQ Ω hΩ hΩR w hCap E
  have hD1 : 1 ≤ D := hD₀.trans hD
  have hDp : 0 < D := by linarith
  have hRD : D < R := by linarith
  have hR0 : 0 ≤ R := by linarith
  let O : Set R3 := {x | R < ‖x‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hO0 : O ⊆ ({0}ᶜ : Set R3) := fun x hx =>
    norm_ne_zero_iff.mp (ne_of_gt (hR0.trans_lt hx))
  have hOaway : O ⊆ (range g.molecule.position)ᶜ := by
    rintro x hx ⟨i, rfl⟩
    exact (hNuc i).not_gt (hRD.trans (show R < ‖g.position i‖ from hx))
  have hbs := (physicalProjected_contDiffOn hn hi (0 : Fin 3) hb hbe).mono hOaway
  have hsite (i : Fin 3) (x : R3) (hx : R ≤ ‖x‖) : x - g.position i ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at hx
    exact hRD.not_ge (hx.trans (hNuc i))
  have hSiteS (i : Fin 3) :
      ContDiffOn ℝ ∞ (fun x : R3 => radialSiteWeight κ p ‖x - g.position i‖) O := by
    intro x hx
    have hd : ContDiffAt ℝ ∞ (fun y : R3 => y - g.position i) x :=
      contDiffAt_id.sub contDiffAt_const
    have hn := hd.norm ℝ (hsite i x hx.le)
    have hp0 : 0 < ‖x - g.position i‖ := norm_pos_iff.mpr (hsite i x hx.le)
    unfold radialSiteWeight
    exact (((contDiffAt_const (c := -κ)).mul hn).exp.mul (hn.rpow_const_of_ne hp0.ne')).contDiffWithinAt
  have hSiteC (i : Fin 3) :
      ContinuousOn (fun x : R3 => radialSiteWeight κ p ‖x - g.position i‖) {x | R ≤ ‖x‖} := by
    intro x hx
    have hd : ContinuousAt (fun y : R3 => y - g.position i) x := continuousAt_id.sub continuousAt_const
    have hn := hd.norm
    have h0 := norm_ne_zero_iff.mpr (hsite i x hx)
    have he : ContinuousAt (fun y : R3 => Real.exp (-κ * ‖y - g.position i‖)) x :=
      Real.continuous_exp.continuousAt.comp (hn.const_mul (-κ))
    have hp : ContinuousAt (fun y : R3 => ‖y - g.position i‖ ^ p) x :=
      hn.rpow_const (Or.inl h0)
    exact (he.mul hp).continuousWithinAt
  have hS : ContinuousOn S O := (ContDiffOn.sum fun i _ => hSiteS i).continuousOn
  have hSP (x : R3) (hx : x ∈ O) : 0 < S x := by
    dsimp [S]
    have hp0 (i : Fin 3) : 0 < ‖x - g.position i‖ := norm_pos_iff.mpr (hsite i x hx.le)
    exact Finset.sum_pos (fun i _ => mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hp0 i) _))
      Finset.univ_nonempty
  have hb₀S : ContDiffOn ℝ ∞ b₀ O := ContDiffOn.sum fun i _ => contDiffOn_const.mul (hSiteS i)
  have hb₀C : ContinuousOn b₀ {x | R ≤ ‖x‖} :=
    continuousOn_finsetSum _ fun i _ => (hSiteC i).const_mul (c i)
  have hSource := hRes D hD g hNuc hn hi hO hO0
    (fun x hx => hR.trans (show R < ‖x‖ from hx).le) hbs
    (hbe.mono fun _ h _ => h) hS hSP hρ hNorm hRef
  have hDecay := physicalSignedDifference_decay (p := p) hn hi.1 hb hρc hbe hρ hκ g.position c
  have hg := physicalSigned_trace_to_gauge hDp hκ hI hR0
    (by positivity : 0 ≤ 2 * C * M₀ + A) hε hM hb.continuousOn hb₀C hbs hb₀S
    hDecay hV hSource hq hqs hqP hSuper hTrace hTraceQ hΩ hΩR hCap
  have hw : ContDiffOn ℝ ∞ w Ω :=
    (((contDiffOn_const.mul contDiffOn_norm).add
      (contDiffOn_const.mul contDiffOn_log_norm)).exp).mono (hΩR.trans hO0)
  exact ⟨((hbs.sub hb₀S).mono hΩR).div hw (fun _ _ => (Real.exp_pos _).ne'),hg⟩

end MolecularGround.Fractional.ReciprocalCrossing
