module
public import MolecularGround.Analysis.ContinuumEdgeLensAdmissible
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumContour_admissible_lens_bound :
    ∃ K : ℝ, 1 < K ∧ ∀ mol : Molecule, ∃ C : ℝ, 0 < C ∧
    ∀ (hLC : LocalCompactness) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (R T B A θend : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hB : 0 ≤ B) (hRA : R ≤ A)
    (hθB : ∀ r,|θ r| ≤ B) (hτ : ∀ r,|r*deriv θ r| ≤ T)
    (hleft : ∀ r ≤ R,θ r=0) (hright : ∀ r ≥ A,θ r=θend)
    (hN : ∀ i, Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (e γ ρ α β s l u t : ℝ) (he : 0 < e)
    (hγ : 0 < 2*θend+γ) (hγ' : 2*θend+γ < Real.pi)
    (hρ : K ≤ ρ) (hβ : |β| ≤ Real.pi)
    (hQρ : ∀ i,2*(4*‖mol.position i‖+1) ≤ ρ/K)
    (hRK : R ≤ ρ/K) (hsK : ρ/K < s) (htK : t < K*ρ)
    (hs : ρ/2 < s) (hst₀ : s < l) (hst₁ : l ≤ u) (hst₂ : u < t) (ht : t < 2*ρ)
    (hflat : ∀ r∈Ioo (ρ/K) (K*ρ), θ r=α ∧ r*deriv θ r=0)
    (g : ContinuumL2),
    let Ω := continuumAnnulus (ρ/K) (K*ρ)
    (∀ᵐ x : R3,x ∈ Ω → g x=0) →
    let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
    let hQ : ∀ i,4*‖mol.position i‖+1 ≤ R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    let A₀ := mol.continuumContourOperator W θ hθ E R T hR hT hQ hτ
    IsUnit A₀ →
    ∃ (T' B' : ℝ) (hT' : 0 ≤ T') (hB' : 0 ≤ B'),
      let θ' := continuumLensProfile θ β s l u t
      ∃ (hθ' : ContDiff ℝ ∞ θ') (hτ' : ∀ r, |r*deriv θ' r| ≤ T'),
      (∀ r,|θ' r| ≤ B') ∧
      (∀ r ≤ R,θ' r=0) ∧ (∀ r ≥ max A t,θ' r=θend) ∧
      (∀ r∈Icc l u,θ' r=α+β) ∧
      let A₁ := mol.continuumContourOperator W θ' hθ' E R T' hR hT' hQ hτ'
      IsUnit A₁ ∧
      let u₀ := continuumL2FormSolution A₀ (continuumSlopeWeightedSource θ hθ T hT hτ g)
      let u₁ := continuumL2FormSolution A₁ (continuumSlopeWeightedSource θ' hθ' T' hT' hτ' g)
      let D := 1+Real.sqrt ρ+Real.sqrt ‖E‖*ρ
      ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc s t),
        ‖u₁ (r • (w:R3))‖ ≤ C*D^2*Real.exp (C*|β| * D)*l2NormOn Ω u₀ := by
  obtain ⟨K,hK,hCont⟩ := continuumAnnulus_uniform_continuation_joint
  refine ⟨K,hK,fun mol=>?_⟩
  obtain ⟨C,hC,hCont⟩ := hCont mol
  refine ⟨C,hC,?_⟩
  intro hLC W Cpot hCpot hW hWkin θ hθ R T B A θend hR hT hB hRA hθB hτ hleft hright hN
    e γ ρ α β s l u t he hγ hγ' hρ hβ hQρ hRK hsK htK hs hst₀ hst₁ hst₂ ht hflat g Ω hgΩ E hQ A₀ hA₀
  obtain ⟨T',B',hT',hB',hθ',hτ',hB₁,hLeft,hRight,hMid,hUnit,hTransport⟩ :=
    mol.continuumEdgeLens_admissible_transport K hK hLC W Cpot hCpot hW hWkin θ hθ R T B A θend hR hT hB hRA
      hθB hτ hleft hright hN e γ ρ α β s l u t he hγ hγ' hρ hβ hRK hsK htK hs hst₀ hst₁ hst₂ ht hflat g hgΩ hA₀
  refine ⟨T',B',hT',hB',hθ',hτ',hB₁,hLeft,hRight,hMid,hUnit,?_⟩
  have hw := mol.continuumContour_lens_plateau_weak W hW θ hθ E R T hR hT hQ hτ α Ω
    (fun x hx=>⟨hRK.trans hx.1.le,hflat _ hx⟩) g hgΩ hA₀
  obtain ⟨v,ε,hε,hv,hLocal,F,hFc,hF,hReal,hM⟩ := hCont ρ α β E hρ hβ hQρ _ ((Lp.memLp _).restrict Ω) hw
  have hρp : 0 < ρ := (zero_lt_one.trans hK).trans_le hρ
  filter_upwards [hTransport v ε F ⟨hε,hv,hLocal,hFc,hF,hReal⟩
    ⟨_,mul_nonneg (by positivity) (l2NormOn_nonneg _ _),hM⟩] with w hw
  filter_upwards [hw,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=s) (b:=t))] with r hr hri
  rw [hr,continuumLensValue,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hrp : 0 < r := ((hR.trans_le hRK).trans hsK).trans hri.1
  obtain ⟨h₁,h₂,h₃⟩ := continuumLensLogPoint_mem _ α β _ _ r hrp le_rfl le_rfl
    (continuumLensProfile_range θ α β s l u t r (hflat r ⟨hsK.trans hri.1,hri.2.trans_lt htK⟩).1)
  exact hM w _ ⟨(Real.log_lt_log (by positivity) (hs.trans hri.1)).trans_le h₁,
    h₂.trans_lt (Real.log_lt_log hrp (hri.2.trans_lt ht)),h₃⟩

end MolecularGround
