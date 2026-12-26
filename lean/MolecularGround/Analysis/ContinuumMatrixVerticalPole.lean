module
public import MolecularGround.Analysis.ContinuumMatrixPoleRemoval
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumVerticalEnergy (z : ℂ) (t : ℝ) : ℂ := z+(t:ℂ)*Complex.I

theorem continuumVerticalEnergy_tendsto (z : ℂ) :
    Tendsto (continuumVerticalEnergy z) (𝓝[>] (0:ℝ)) (𝓝[≠] z) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (continuumVerticalEnergy z) := by unfold continuumVerticalEnergy;fun_prop
    have h := hc.continuousAt (x:=(0:ℝ)).tendsto
    have he : continuumVerticalEnergy z 0=z := by simp [continuumVerticalEnergy]
    rw [he] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht
    have h : t≠0 := (show 0<t from ht).ne'
    have hn : continuumVerticalEnergy z t≠z := by
      unfold continuumVerticalEnergy
      intro he
      have hh : (t:ℂ)*Complex.I=0 := add_left_cancel (he.trans (add_zero z).symm)
      exact h (by exact_mod_cast (mul_eq_zero.mp hh).resolve_right Complex.I_ne_zero)
    simpa using hn

theorem continuumMatrixPole_remove_vertical {S : Type*} (s : S → ContinuumL2)
    (T : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1) (z : ℂ)
    (hT : ContinuousAt T z) (hM : MeromorphicAt (fun w=>Ring.inverse (T w)) z)
    (hUnit : ∀ᶠ w in 𝓝[≠] z,IsUnit (T w))
    (hDense : ∀ u : ContinuumL2,(∀ j,continuumMatrixBilinear (s j) u=0)→u=0)
    (hObs : ∀ i j,∀ n:ℕ,0<n→
      Tendsto (fun t : ℝ=>((t:ℂ)*Complex.I)^n*continuumMatrixResolvent (T (continuumVerticalEnergy z t)) (s i) (s j))
        (𝓝[>] (0:ℝ)) (𝓝 0)) :
    IsUnit (T z) := by
  rcases continuum_meromorphic_pole_dichotomy (fun w=>Ring.inverse (T w)) z hM with
    ⟨A,hA,hEq⟩ | ⟨n,hn,G,hG,hGne,hscale⟩
  · exact continuum_isUnit_of_inverse_extends T A z hT hA.continuousAt hEq hUnit
  · exfalso
    apply hGne
    apply continuumMatrixOperator_zero_of_dense_pairs s hDense (G z)
    intro i j
    have hC := continuumMatrixOperator_continuousAt hG.continuousAt
      (continuousAt_const (y:=s i)) (continuousAt_const (y:=s j))
    have hlim := hC.tendsto.comp ((continuumVerticalEnergy_tendsto z).mono_right nhdsWithin_le_nhds)
    have hEq : (fun t : ℝ=>continuumMatrixOperator (G (continuumVerticalEnergy z t)) (s i) (s j))=ᶠ[𝓝[>] (0:ℝ)]
        (fun t : ℝ=>((t:ℂ)*Complex.I)^n*continuumMatrixResolvent (T (continuumVerticalEnergy z t)) (s i) (s j)) := by
      filter_upwards [(continuumVerticalEnergy_tendsto z).eventually hscale] with t ht
      rw [ht,continuumMatrixOperator_smul]
      unfold continuumVerticalEnergy
      rw [add_sub_cancel_left]
      rfl
    exact tendsto_nhds_unique hlim ((hObs i j n hn).congr' hEq.symm)

end MolecularGround
