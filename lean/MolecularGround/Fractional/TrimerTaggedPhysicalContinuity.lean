module

public import MolecularGround.Fractional.TrimerTaggedConfigurationEmbedding
public import MolecularGround.Fractional.TrimerPhysicalFiberNorm

/-! Pointwise physical tagged normalization and graph errors at finite spheres. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem configurationTaggedFiber_sub_ae {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (j : Fin (n + 1)) {u v : Config (n + 1) → H} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) :
    configurationTaggedFiber j (u - v) =ᵐ[volume]
      fun x => configurationTaggedFiber j u x - configurationTaggedFiber j v x := by
  let e := oneLeaves j
  have hU := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.memLp_join hu)
  have hV := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.memLp_join hv)
  filter_upwards [hU, hV] with x hx hy
  change MemLp (fun z => u (putAt j x z)) 2 volume at hx
  change MemLp (fun z => v (putAt j x z)) 2 volume at hy
  have hxy : MemLp (fun z => (u - v) (putAt j x z)) 2 volume := hx.sub hy
  simp only [configurationTaggedFiber, dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy]
  exact MemLp.toLp_sub hx hy

/-- Any continuous representations of two actual configuration fibers
are uniformly close if the whole-configuration graph error is small. -/
theorem exists_tagged_difference_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {ι : Type*} [Fintype ι] (j : Fin (n + 1))
        {u v l m : Config (n + 1) → EuclideanSpace ℂ ι}
        {g h : Fin (n + 1) × Fin 3 → Config (n + 1) → EuclideanSpace ℂ ι},
        HasH2Laplacian u g l → HasH2Laplacian v h m →
        ∀ {U V : R3 → Lp (EuclideanSpace ℂ ι) 2 (volume : Measure (Config n))},
        Continuous U → Continuous V →
        U =ᵐ[volume] configurationTaggedFiber j u → V =ᵐ[volume] configurationTaggedFiber j v →
        ∀ x, ‖U x - V x‖ ≤ C *
          ((eLpNorm (u - v) 2 volume).toReal + (eLpNorm (l - m) 2 volume).toReal) := by
  obtain ⟨C, hC, hRep⟩ := exists_configurationTaggedFiber_continuous
  refine ⟨C, hC, fun {n ι} _ j {u v l m g h} hu hv {U V} hU hV hU' hV' x => ?_⟩
  obtain ⟨W, hW, hW', hB⟩ := hRep j (hu.sub hv)
  have hEq : W = fun x => U x - V x :=
    Measure.eq_of_ae_eq ((hW'.trans (configurationTaggedFiber_sub_ae j
      hu.hasH1Gradient.memLp hv.hasH1Gradient.memLp)).trans (hU'.sub hV').symm) hW (hU.sub hV)
  rw [← congrFun hEq x]
  exact hB x

/-- The actual neutral spin-summed fiber admits a continuous Hilbert
representative with the precise physical square-root density as its norm. -/
theorem neutralPhysicalTaggedFiber_continuous {mol : Molecule} {s : State mol 3}
    (hs : s.IsGround) {ρ : R3 → ℝ} (hρ : ρ =ᵐ[volume] densityOf s.spinor)
    (hc : Continuous ρ) :
    ∃ F : R3 → Trimer.TaggedSpace 2, Continuous F ∧ F =ᵐ[volume] Trimer.taggedFiber s ∧
      ∀ x, ‖F x‖ = Real.sqrt (ρ x) := by
  obtain ⟨C, _, hRep⟩ := exists_configurationTaggedFiber_continuous
  obtain ⟨U, hU, hU', _⟩ := hRep (0 : Fin 3) (neutralSpinor_groundH2 hs)
  let F := fun x => Real.sqrt (3 : ℝ) • U x
  have hF : Continuous F := by
    change Continuous (Real.sqrt (3 : ℝ) • U)
    exact hU.const_smul _
  have hF' : F =ᵐ[volume] Trimer.taggedFiber s := by
    filter_upwards [hU', Trimer.taggedSlice_mem s] with x hx hx'
    change MemLp (fun z => s.spinor (putAt 0 x z)) 2 volume at hx'
    change Real.sqrt (3 : ℝ) • U x = _
    have hSlice : MemLp (Trimer.taggedSlice s x) 2 volume := hx'
    rw [hx, configurationTaggedFiber, dite_eq_left hx', Trimer.taggedFiber, dite_eq_left hSlice]
    change Real.sqrt (3 : ℝ) • hx'.toLp _ = Real.sqrt ((2 : ℝ) + 1) • hx'.toLp _
    norm_num
  have he := physicalTaggedNorm_eq_of_continuous s hρ hc hF' hF
  exact ⟨F, hF, hF', fun x => (congrFun he x).symm⟩

end MolecularGround.Fractional.ReciprocalCrossing
