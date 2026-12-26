module
public import MolecularGround.Analysis.PairShiftedTransport
public import MolecularGround.Analysis.PairCommonSpan
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}
local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

/-- The same physical reduced inverse is available in unweighted L²,
so its adjoint may be tested against arbitrary L² spectator vectors.
Weighted spans are still required for the multipole forcing. -/
theorem SecondExpansion.exists_reducedInverse (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ P R : 𝓗 →L[ℂ] 𝓗,
      (∀ f, HasWeight 0 f → ∃ v, IsLevelPart mol (L+1/2*slow.rate^2) f v ∧
        toWeighted 0 v=P (toWeighted 0 f)) ∧
      ∀ j J l l₀ X U, X∈C → U∈({0}ᶜ:Set (Config 1)) →
        let u := E.doubleTerm j J l l₀ X U ∘ oneConfig
        let f := E.bidegreeSource j J l l₀ X U ∘ oneConfig
        HasWeight 0 u ∧ HasWeight 0 f ∧
          toWeighted 0 u=P (toWeighted 0 u)+R (toWeighted 0 f) ∧ P (toWeighted 0 f)=0 := by
  obtain ⟨T,hT,h⟩ := E.exists_commonWeightedH2Span hC hm levels inverse
  have hb : L+1/2*slow.rate^2<0 := slow.level_neg
  have hκ : 0<Real.sqrt (-2*(L+1/2*slow.rate^2)) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨P,R,hPR,hP⟩ := exists_isReducedInverse levels inverse mol hb (le_rfl (a:=0)) hκ
  refine ⟨P,R,hP,?_⟩
  intro j J l l₀ X U hX hU
  obtain ⟨N,v,hv,hspan,hrep,hsource⟩ := h J
  let u := E.doubleTerm j J l l₀ X U ∘ oneConfig
  let f := E.bidegreeSource j J l l₀ X U ∘ oneConfig
  have hu : HasWeight 0 u := (aeSpan_hasWeight hv (E.doubleTerm_mem_aeSpan hspan j l l₀ X hU)).mono hT.le
  have hf : HasWeight 0 f := (hsource j l l₀ X U hX hU).mono hT.le
  have hfLp : MemLp (E.bidegreeSource j J l l₀ X U) 2 volume := by
    have h' := (hf.memLp le_rfl).comp_measurePreserving oneConfig.symm.measurePreserving
    have he : f ∘ oneConfig.symm = E.bidegreeSource j J l l₀ X U := by
      funext y
      simp only [f,Function.comp_apply,oneConfig.apply_symm_apply]
    rwa [he] at h'
  have hw := E.bidegree_weak hC hm j J l l₀ hX hU hfLp
  have hs := (solves_toWeighted_iff le_rfl hu hf).2 hw
  exact ⟨hu,hf,hPR.eq_add _ _ hs,hPR.eq_zero _ _ hs⟩

/-- At every unit angle the next coefficient is the level part
plus a fixed unweighted reduced inverse of its previous transport and
strictly lower forcing. -/
theorem SecondExpansion.exists_shiftedInverse (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ P R : 𝓗 →L[ℂ] 𝓗,
      (∀ f, HasWeight 0 f → ∃ v, IsLevelPart mol (L+1/2*slow.rate^2) f v ∧
        toWeighted 0 v=P (toWeighted 0 f)) ∧
      ∀ i n l₀ l X U, X∈C → U∈({0}ᶜ:Set (Config 1)) → ‖X‖=1 → ‖U‖=1 →
        let u := E.doubleCoeff (i+1) n l₀ l X U ∘ oneConfig
        let f := fun y=> -(E.shiftedTransport i n l₀ l X U (oneConfig y)+E.shiftedLower i n l₀ l X U (oneConfig y))
        HasWeight 0 u ∧ HasWeight 0 f ∧
          toWeighted 0 u=P (toWeighted 0 u)+R (toWeighted 0 f) ∧ P (toWeighted 0 f)=0 := by
  obtain ⟨P,R,hP,h⟩ := E.exists_reducedInverse hC hm levels inverse
  refine ⟨P,R,hP,?_⟩
  intro i n l₀ l X U hX hU hXn hUn
  let j := slow.index+n
  let J := slow.index+i+1
  let a := E.unitAmplitude l l₀ X U
  have ha : a≠0 := (E.unitAmplitude_pos l l₀ X U).ne'
  let u := E.doubleCoeff (i+1) n l₀ l X U ∘ oneConfig
  let f := fun y=> -(E.shiftedTransport i n l₀ l X U (oneConfig y)+E.shiftedLower i n l₀ l X U (oneConfig y))
  obtain ⟨hu,hf,hinv,hker⟩ := h j J l l₀ X U hX hU
  have hUeq : E.doubleTerm j J l l₀ X U ∘ oneConfig = fun y=>(a:ℂ) • u y := by
    funext y
    rw [Function.comp_apply,E.doubleTerm_unit j J l l₀ hXn hUn]
    simp only [Complex.real_smul]
    rfl
  have hFeq : E.bidegreeSource j J l l₀ X U ∘ oneConfig =ᵐ[volume] fun y=>(a:ℂ) • f y := by
    have h' := oneConfig.measurePreserving.quasiMeasurePreserving.ae (E.shiftedTransport_eq_source hD hC hm i n l₀ l hXn hUn hX hU)
    filter_upwards [h'] with y hy
    dsimp [f,Function.comp_apply] at *
    simpa only [j,J,a,Complex.real_smul,mul_neg,neg_neg] using congrArg Neg.neg hy
  have hac : (a:ℂ)≠0 := by exact_mod_cast ha
  have huc : HasWeight 0 u := ((hu.const_smul (a:ℂ)⁻¹).congr (ae_of_all _ fun y=>by
    rw [hUeq]
    change (a:ℂ)⁻¹ • ((a:ℂ) • u y)=u y
    rw [smul_smul,inv_mul_cancel₀ hac,one_smul]))
  have hfc : HasWeight 0 f := ((hf.const_smul (a:ℂ)⁻¹).congr (hFeq.mono fun y hy=>by
    change (a:ℂ)⁻¹ • (E.bidegreeSource j J l l₀ X U ∘ oneConfig) y=f y
    rw [hy]
    change (a:ℂ)⁻¹ • ((a:ℂ) • f y)=f y
    rw [smul_smul,inv_mul_cancel₀ hac,one_smul]))
  have hue : toWeighted 0 (E.doubleTerm j J l l₀ X U ∘ oneConfig)=(a:ℂ) • toWeighted 0 u := by
    rw [hUeq,toWeighted_const_smul huc]
  have hfe : toWeighted 0 (E.bidegreeSource j J l l₀ X U ∘ oneConfig)=(a:ℂ) • toWeighted 0 f := by
    rw [toWeighted_congr hFeq,toWeighted_const_smul hfc]
  rw [hue,hfe,map_smul,map_smul,←smul_add] at hinv
  rw [hfe,map_smul] at hker
  exact ⟨huc,hfc,(smul_right_injective _ hac) hinv,(smul_eq_zero.1 hker).resolve_left hac⟩

end PairConeInitial
end MolecularGround
