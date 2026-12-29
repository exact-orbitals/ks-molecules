module

public import MolecularGround.Fractional.TrimerTaggedSpectatorHessian
public import MolecularGround.Fractional.TrimerTaggedReferenceCutoff
public import MolecularGround.Fractional.TrimerTaggedSpectatorPairing
public import MolecularGround.Fractional.TrimerMatchingResidual
public import MolecularGround.Fractional.TrimerNeutralLocalWeak

/-! Actual tagged vector weak Laplacian with a quantitative directional
lower bound for the inhomogeneous matching argument. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer Trimer.AtomicTrial AtomicProfile

set_option maxHeartbeats 1100000 in
/-- The norm comparison uses the same normalized physical neutral vector and
the supplied accurate trial. No spectator or energy witness is changed. -/
theorem eventually_physicalTaggedDirectional (A : ℝ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
        {B : ℝ} (T : AtomicTrial (D/8) B) (v : Fin 3 × Bool → SpinAmplitude)
        (hv : ∀ a, ‖v a‖ = 1), Accurate T A →
        ∀ K : Set R3, IsCompact K → (∀ x ∈ K, 0 < siteDistance g x) →
        ∃ (F U l : R3 → TaggedSpace 2) (G : Fin 3 → R3 → TaggedSpace 2),
          Continuous F ∧ F =ᵐ[volume] taggedFiber P.neutral ∧ Continuous U ∧
          EqOn U (F - T.matchingVector g v hv P.neutralRate) K ∧
          HasH2Laplacian U G l ∧
          ∀ᵐ x ∂volume, x ∈ K → siteDistance g x ≤ D^4 → 4/siteDistance g x ≤ δ →
            2 * (neutralLocalPotential g P.neutral P.ion C x * ‖U x‖^2 -
              (matchingCost A * (1/siteDistance g x^2 + 1/D^2) *
                siteSum g P.neutralRate x) * ‖U x‖) ≤ ⟪U x,l x⟫_ℝ := by
  obtain ⟨C, δ, hC, hδ, hFloor⟩ := eventually_localIonicForm
  refine ⟨C, δ, hC, hδ, ?_⟩
  filter_upwards [hFloor, AtomicTrial.eventually_matchingResidual A]
    with D hFloor hRes g P B T v hv hAcc K hK hPos
  let e := oneLeaves (0 : Fin 3)
  let R := T.matchingVector g v hv P.neutralRate
  let φ := T.matchingProfile g v P.neutralRate
  obtain ⟨M, F, hFc, hFae, hF₂, hM, hSat, hSum⟩ := neutralTaggedHessian P.hn.1
  obtain ⟨R₀, hR₀, hRa, hRL⟩ := T.matchingVector_compactExtension g v hv hK hPos P.neutralRate
  let L := fun X => ∑ i : Fin 3, M (0,i) (0,i) X
  let lF := fun x => Real.sqrt 3 • configurationTaggedFiber 0 L x
  let U := F - R₀
  let l := lF - Δ R₀
  have hU : Continuous U := hFc.sub hR₀.smooth.continuous
  have hR : EqOn U (F - R) K := fun x hx => by
    change F x - R₀ x = F x - R x
    rw [hRa hx]
  refine ⟨F,U,l,_,hFc,hFae,hU,hR,hF₂.sub hR₀.hasH2Laplacian_of_compact,?_⟩
  have hLM : MemLp L 2 volume := memLp_finsetSum _ fun i _ => (hM (0,i)).memLp_gradient (0,i)
  have hL₀ := configurationTaggedFiber_coe_ae 0 hLM
  have hE := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.ae_join_staying hSum)
  filter_upwards [hFae, taggedFiber_coe P.neutral, hL₀, hSat, hE]
    with x hxF hxA hxL hxSat hxE
  intro hx hxD hxGap
  obtain ⟨r, hr, hrB⟩ := hRes g P T v hv hAcc x (hPos x hx)
  let f : Spins 3 → Config 2 → ℂ := fun σ y =>
    Real.sqrt 3 • P.neutral.ψ σ (putAt 0 x y) - φ x y σ
  let m : Spins 3 → Config 2 → ℂ := fun σ y =>
    Real.sqrt 3 • (∑ p : Fin 2 × Fin 3, M (e (.inr p.1),p.2) (e (.inr p.1),p.2)
      (putAt 0 x y) σ) - Δ (φ x) y σ
  have hφ₂ := (T.matchingProfile_test g v P.neutralRate x).hasH2Laplacian_of_compact
  let dφ (σ : Spins 3) (p : Fin 2 × Fin 3) (y : Config 2) := partialDeriv p (φ x) y σ
  let dF (σ : Spins 3) (p : Fin 2 × Fin 3) (y : Config 2) :=
    Real.sqrt 3 • P.neutral.grad σ (e (.inr p.1),p.2) (putAt 0 x y)
  let dU (σ : Spins 3) (p : Fin 2 × Fin 3) (y : Config 2) := dF σ p y - dφ σ p y
  have h₂ (σ : Spins 3) : HasH2Laplacian (f σ) (dU σ) (m σ) := by
    have hφσ := hφ₂.clm ((EuclideanSpace.proj (𝕜 := ℂ) σ).restrictScalars ℝ)
    exact (hxSat σ).sub hφσ
  have hUF : ∀ᵐ y, ∀ σ, U x y σ = f σ y := by
    change ∀ᵐ y, ∀ σ, (F x - R₀ x) y σ = f σ y
    rw [hxF, hRa hx]
    filter_upwards [Lp.coeFn_sub (taggedFiber P.neutral x) (R x), hxA,
      T.matchingVector_coe g v hv P.neutralRate x] with y he hy hφ
    intro σ
    change (taggedFiber P.neutral x - R x) y σ = f σ y
    rw [he, Pi.sub_apply, PiLp.sub_apply, hy, hφ]
    norm_num [f, φ, R, State.spinor]
  have hFloorU (σ : Spins 3) :
      neutralLocalPotential g P.neutral P.ion C x * (∫ y, ‖f σ y‖^2) ≤
        energyForm g.molecule (f σ) (dU σ) +
          (∫ y, g.molecule.tagEnergy (oneAt x) y * ‖f σ y‖^2) -
          P.neutral.energy * (∫ y, ‖f σ y‖^2) := by
    have hbound : ∀ i, siteDistance g x ≤ ‖pos (oneAt x) 0 - g.position i‖ :=
      fun i => siteDistance_le g x i
    have h := hFloor g P.ion P.hi.1 (oneAt x) (siteDistance g x) (hPos x hx)
      hxD hbound hxGap (h₂ σ).hasH1Gradient
    unfold neutralLocalPotential
    linarith only [h]
  refine taggedDirectionalLower (oneAt x) P.neutral.energy _ _ h₂ hUF ?_ hFloorU hrB
  have hSL := Lp.coeFn_smul (Real.sqrt 3) (configurationTaggedFiber 0 L x)
  filter_upwards [Lp.coeFn_sub (lF x) (Δ R₀ x), hSL, hxL, hxE, hr] with y hy hSLy hyL hyE hyr
  intro σ
  let W := g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y - P.neutral.energy
  let Λ := ∑ p : Fin 2 × Fin 3, M (e (.inr p.1),p.2) (e (.inr p.1),p.2) (putAt 0 x y) σ
  have hCoul : g.molecule.coulombEnergy (putAt 0 x y) =
      g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y :=
    coulombEnergy_join g.molecule e (oneAt x) y
  let p := EuclideanSpace.proj (𝕜 := ℂ) σ
  have hAct : (2 * W) • P.neutral.ψ σ (putAt 0 x y) =
      L (putAt 0 x y) σ + Λ := by
    have h := congrArg p hyE
    change p ((2 * (g.molecule.coulombEnergy (putAt 0 x y) - P.neutral.energy)) •
      P.neutral.spinor (putAt 0 x y)) =
      p (L (putAt 0 x y) + ∑ q : Fin 2 × Fin 3,
        M (e (.inr q.1),q.2) (e (.inr q.1),q.2) (putAt 0 x y)) at h
    rw [hCoul,map_add,map_sum] at h
    exact h
  have hAct' : Real.sqrt 3 • L (putAt 0 x y) σ =
      Real.sqrt 3 • ((2*W) • P.neutral.ψ σ (putAt 0 x y) - Λ) :=
    congrArg (fun z : ℂ => Real.sqrt 3 • z) (eq_sub_of_add_eq hAct.symm)
  have hresY : r y σ =
      -(1/2 : ℝ) • (Δ R x y σ) +
        (-(1/2 : ℝ) • (Δ (φ x) y σ) + W • φ x y σ) := by
    rw [hyr]
    rfl
  have hlY : l x y σ = Real.sqrt 3 • L (putAt 0 x y) σ - Δ R x y σ := by
    change (lF x - Δ R₀ x) y σ = _
    rw [hy, hRL hx]
    change ((Real.sqrt 3 • configurationTaggedFiber 0 L x) y - Δ R x y) σ = _
    rw [PiLp.sub_apply, hSLy, Pi.smul_apply, PiLp.smul_apply, hyL]
  rw [hlY, hAct', hresY]
  change Real.sqrt 3 • ((2*W) • P.neutral.ψ σ (putAt 0 x y) - Λ) - Δ R x y σ =
    -(Real.sqrt 3 • Λ - Δ (φ x) y σ) +
      (2 * W) • (Real.sqrt 3 • P.neutral.ψ σ (putAt 0 x y) - φ x y σ) +
      (2 : ℝ) • (-(1/2 : ℝ) • (Δ R x y σ) +
        (-(1/2 : ℝ) • (Δ (φ x) y σ) + W • φ x y σ))
  module

end MolecularGround.Fractional.ReciprocalCrossing
