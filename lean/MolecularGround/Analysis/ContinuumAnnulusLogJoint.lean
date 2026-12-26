module
public import MolecularGround.Analysis.ContinuumLogStripJoint
open Set Filter MeasureTheory Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
/-- Quantitative scalar radial continuation of an L² weak molecular
plateau solution, in logarithmic radius, across a finite sequence of
small rotations. The physical initial trace is represented continuously
on the first shrunken annulus. -/
theorem continuumAnnulus_log_continuation_joint :
    ∃ c₀ C₀ c D : ℝ, 0<c₀ ∧ c₀ ≤ 1/16 ∧ 0<C₀ ∧ 0<c ∧ c ≤ 1/16 ∧ 1 ≤ D ∧
      ∀ (mol : Molecule) (lo hi ε α δ a b : ℝ) (E : ℂ) (N : ℕ),
      0<lo  →  0<hi  →  0<ε  →  ε ≤ 1/16  →  |δ| ≤ 1  →  8*|δ| < c*ε  →  a<b  → 
      (∀ y∈continuumAnnulus lo hi,
        (∀ a,2*(4*‖mol.position a‖+1) ≤ ‖y‖) ∧
        2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖) ≤ 1/(ε*‖y‖)^2)  → 
      (continuumAnnulus (Real.exp a) (Real.exp b)⊆
        continuumAnnulusAt (lo*(1+2*ε)) (hi/(1+2*ε)) ε (N+1))  → 
      ∀ u₀ : R3 → ℂ, MemLp u₀ 2 (volume.restrict (continuumAnnulus lo hi))  → 
      HasWeakLaplacianIn (continuumAnnulus lo hi) u₀
        (fun x=>mol.continuumPlateauRealCoefficient α E x*u₀ x)  → 
      let M := C₀*(ε*lo)^(-(3:ℝ)/2)*l2NormOn (continuumAnnulus lo hi) u₀
      ∃ v : ContinuumAnnulusTrace mol α E (continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε))) M,
        (∀ y∈continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε)),
          ∀ᵐ x, x∈ball y (c₀*(ε*‖y‖))  →  u₀ x=v.value x) ∧
        ∃ F : ContinuumSphere → ℂ → ℂ,
          ContinuousOn (fun p : ContinuumSphere × ℂ =>F p.1 p.2)
            (univ×ˢcontinuumLogSector a b ((N:ℝ)*δ)) ∧
          (∀ ω,AnalyticOnNhd ℂ (F ω) (continuumLogSector a b ((N:ℝ)*δ))) ∧
          (∀ (ω : ContinuumSphere) (t : ℝ), a<t → t<b → F ω t=v.value (Real.exp t • (ω:R3))) ∧
          ∀ ω z,z∈continuumLogSector a b ((N:ℝ)*δ) → ‖F ω z‖ ≤ M*D^(N+1) := by
  obtain ⟨c₀,C₀,hc₀,hc₀16,hC₀,hInit⟩ := continuumAnnulus_initial
  obtain ⟨c,D,hc,hc16,hD,hIter⟩ := continuumAnnulus_iteration
  refine ⟨c₀,C₀,c,D,hc₀,hc₀16,hC₀,hc,hc16,hD,
    fun mol lo hi ε α δ a b E N hlo hhi hε hε16 hδ hstep hab hGeom hFinal u₀ hu₀ hw₀=>?_⟩
  intro M
  let lo' := lo*(1+2*ε)
  let hi' := hi/(1+2*ε)
  let Ω := continuumAnnulus lo' hi'
  have hq : 1 ≤ 1+2*ε := by linarith
  have hlo' : 0<lo' := mul_pos hlo (by linarith)
  have hhi' : 0<hi' := div_pos hhi (by linarith)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (l2NormOn_nonneg _ _)
  obtain ⟨v,hv⟩ := hInit mol lo hi ε α E hlo hhi hε hε16 hGeom u₀ hu₀ hw₀
  have hGeom' (y : R3) (hy : y∈Ω) := hGeom y
    (show y∈continuumAnnulus lo hi from
      ⟨(le_mul_of_one_le_right hlo.le hq).trans_lt hy.1,
        hy.2.trans_le (div_le_self hhi.le hq)⟩)
  obtain ⟨u,G,huEq,hu,hLinks⟩ := hIter mol lo' hi' ε α δ M E hlo' hhi' hε hε16 hM hδ hstep
    hGeom' v.value v.smooth v.weak v.bound
  refine ⟨v,hv,?_⟩
  obtain ⟨F,hFC,hFa,hFagree,hFb⟩ := continuumLogStrip_functions_joint lo' hi' ε c δ M D a b N hlo' hhi' hε hε16 hc hc16 hstep hab
    hM hD hFinal u G (fun n=>(hu n).1.continuousOn) hLinks
  have hCover : continuumLogSector a b ((N:ℝ)*δ)⊆
      ⋃ n : Fin (N+1), continuumLogStrip a b ((n.val:ℝ)*δ) (c*ε/4) := by
    intro z hz
    exact continuumLogStrip_cover a b δ (c*ε/4) (by positivity) (by linarith [mul_pos hc hε]) N z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  refine ⟨F,hFC.mono (fun p hp=>⟨hp.1,hCover hp.2⟩),fun ω=>(hFa ω).mono hCover,?_,fun ω z hz=>hFb ω z (hCover hz)⟩
  intro ω t ht₀ ht₁
  have hω : ‖(ω:R3)‖=1 := by simpa [mem_sphere,dist_zero_right] using ω.property
  let y := Real.exp t • (ω:R3)
  have hy : y∈continuumAnnulus (Real.exp a) (Real.exp b) := by
    have hnorm : ‖y‖=Real.exp t := by unfold y;rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,hω,mul_one]
    exact ⟨by rw [hnorm];exact Real.exp_lt_exp.mpr ht₀,by rw [hnorm];exact Real.exp_lt_exp.mpr ht₁⟩
  have hy1 : y∈continuumAnnulusAt lo' hi' ε 1 :=
    continuumAnnulusAt_subset lo' hi' ε hlo' hhi' hε (by omega) (hFinal hy)
  have hny : 0<‖y‖ := by unfold y;rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,hω,mul_one];positivity
  have hsub : ball y (c*(ε*‖y‖))⊆continuumAnnulusAt lo' hi' ε 0 :=
    (ball_subset_ball (mul_le_of_le_one_left (by positivity) (by linarith))).trans
      (continuumAnnulusAt_ball_subset lo' hi' ε hlo' hhi' hε (by linarith) 0 y hy1)
  have hCenter := (hLinks 0).agreement_center (hu 0).1.continuousOn y hy1 (by positivity) hsub
  have ht : (t:ℂ)∈continuumLogStrip a b (((0:ℕ):ℝ)*δ) (c*ε/4) := by
    change a<(t:ℂ).re ∧ (t:ℂ).re<b ∧ |(t:ℂ).im-((0:ℕ):ℝ)*δ|<c*ε/4
    simpa only [Complex.ofReal_re,Complex.ofReal_im,Nat.cast_zero,zero_mul,sub_zero,abs_zero] using
      (show a<t ∧ t<b ∧ 0<c*ε/4 from ⟨ht₀,ht₁,by positivity⟩)
  rw [hFagree ω 0 (Nat.zero_le N) ht]
  change G 0 (continuumLogRay (ω:R3) (((0:ℕ):ℝ)*δ) (t:ℂ))=v.value y
  rw [continuumLogRay_phase]
  simp only [Nat.cast_zero,zero_mul,Complex.ofReal_im,sub_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,Complex.ofReal_re]
  rw [←hCenter,huEq]

end MolecularGround

