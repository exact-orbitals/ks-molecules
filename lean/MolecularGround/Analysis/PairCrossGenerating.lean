module
public import MolecularGround.Analysis.PairCharacteristicODE
open Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- The cross convolution's generating potential is exactly the physical
normalized inverse-distance difference, not a fitted or formal kernel. -/
theorem exists_pairCrossGenerating_eq {m : ℕ} (X : Config m) (U : Config 1)
    (h : ∀ ν,pos (pairUnit X) ν≠0) :
    ∃ R>0,∀ t : ℝ,0<t → t<R →
      (t:ℂ)*pairPowerSum (fun n=>(normalizedCrossCoeff X U (n+1):ℂ)) t=
        ((pairCrossCoulomb (pairUnit X) (pairUnit U) t -
          pairCrossCoulomb (pairUnit X) (pairUnit U) 0:ℝ):ℂ) := by
  obtain ⟨r,hr⟩ := pairCrossCoulomb_hasFPowerSeriesAt (pairUnit X) (pairUnit U) h
  obtain ⟨R,hR,hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have hR0 : 0<(R:ℝ) := by exact_mod_cast hR
  refine ⟨R,hR0,fun t ht htR=>?_⟩
  have hmem : t∈eball (0:ℝ) r := by
    apply eball_subset_eball hRr.le
    rw [eball_coe,mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htR
  have hs := hr.hasSum hmem
  have hs' : HasSum (fun n=>t^n*normalizedCrossCoeff X U n)
      (pairCrossCoulomb (pairUnit X) (pairUnit U) t) := by
    convert hs using 1
    · funext n
      simp [normalizedCrossCoeff,FormalMultilinearSeries.ofScalars_apply_eq,mul_comm]
    · simp
  have hsc := hs'.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  have hsC : HasSum (pairPowerTerm (fun n=>(normalizedCrossCoeff X U n:ℂ)) t)
      ((pairCrossCoulomb (pairUnit X) (pairUnit U) t:ℝ):ℂ) := by
    convert hsc using 1
    · funext n
      simp [pairPowerTerm,Function.comp_apply]
    · rfl
  have hzero : normalizedCrossCoeff X U 0=pairCrossCoulomb (pairUnit X) (pairUnit U) 0 := by
    unfold normalizedCrossCoeff pairCrossCoeff pairCrossCoulomb multipole
    simp
  have he := hsC.summable.tsum_eq_zero_add
  rw [hsC.tsum_eq] at he
  change (↑(pairCrossCoulomb (pairUnit X) (pairUnit U) t):ℂ)=
    (↑t)^0*(normalizedCrossCoeff X U 0:ℂ)+
      ∑' n,(↑t:ℂ)^(n+1)*(normalizedCrossCoeff X U (n+1):ℂ) at he
  simp only [pow_zero,one_mul,hzero,pow_succ] at he
  have htseq : (∑' n,(↑t:ℂ)^n*↑t*(normalizedCrossCoeff X U (n+1):ℂ))=
      (t:ℂ)*pairPowerSum (fun n=>(normalizedCrossCoeff X U (n+1):ℂ)) t := by
    unfold pairPowerSum
    rw [←tsum_mul_left]
    congr 1
    funext n
    ring
  rw [htseq] at he
  push_cast
  linear_combination he.symm
end MolecularGround
