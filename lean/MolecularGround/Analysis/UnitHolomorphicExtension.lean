module
public import MolecularGround.Analysis.ComplexTaylorExtension
public import MolecularGround.Analysis.UnitAnalyticInterior
open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quantitative joint complexification at the unit scale, from all coordinate factorial bounds.
The extension is analytic on a complex Euclidean ball, not just on separate coordinate lines. -/
theorem exists_complexTaylor_extension (D : ℝ) (hD : 0 < D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧
      ∀ (f : EuclideanSpace ℝ ι → ℂ), ContDiff ℝ ∞ f →
      ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ ball 0 (1/8), ∀ w : List ι, ‖partialWord w f x‖ ≤ M*D^w.length*(w.length.factorial:ℝ)) →
      ∃ F : EuclideanSpace ℂ ι → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧
        (∀ x ∈ ball 0 r, F (realEmbed x) = f x) ∧ ∀ z ∈ ball 0 r, ‖F z‖ ≤ 2*M := by
  let Q := max 1 ((Fintype.card ι:ℝ)*D)
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r := min (1/8:ℝ) (1/(2*Q))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr8 : r ≤ 1/8 := min_le_left _ _
  have hrQ : Q*r ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1/8:ℝ) (1/(2*Q))) hQ.le
    change Q*r ≤ Q*(1/(2*Q)) at hh
    exact hh.trans_eq (by field_simp)
  refine ⟨r,hr,hr8,fun f hf M hM hword => ?_⟩
  let p := complexTaylorSeries f
  have hbound (n : ℕ) : ‖p n‖ ≤ M*Q^n := by
    apply (complexTaylorSeries_norm_le hf hM hD.le (hword 0 (mem_ball_self (by norm_num))) n).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) hM
  let r' : NNReal := ⟨r,hr.le⟩
  have hrad : (r':ENNReal) ≤ p.radius := p.le_radius_of_bound M fun n => by
    have h := mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hr.le n)
    change ‖p n‖*r^n ≤ M
    refine h.trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_of_le_one_right hM (pow_le_one₀ (show 0 ≤ Q*r by positivity) (show Q*r ≤ 1 by linarith))
  have hradpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hrad
  have hsub : ball (0:EuclideanSpace ℂ ι) r ⊆ eball 0 p.radius := by
    change ball (0:EuclideanSpace ℂ ι) (r':ℝ) ⊆ _
    rw [← eball_coe]
    exact eball_subset_eball hrad
  have hnorm (z : EuclideanSpace ℂ ι) (hz : z ∈ ball 0 r) : Q*‖z‖ ≤ 1/2 := by
    have hz' : ‖z‖ ≤ r := (by simpa [mem_ball,dist_zero_right] using hz : ‖z‖<r).le
    exact (mul_le_mul_of_nonneg_left hz' hQ.le).trans hrQ
  refine ⟨p.sum,(p.hasFPowerSeriesOnBall hradpos).analyticOnNhd.mono hsub,?_,?_⟩
  · intro x hx
    have hx' : realEmbed x ∈ ball (0:EuclideanSpace ℂ ι) r := by simpa using realEmbed_ball (z:=0) hx
    apply complexTaylorSeries_agrees hf hM hD.le hword (ball_subset_ball hr8 hx)
    · have h := hnorm (realEmbed x) hx'
      rw [LinearIsometry.norm_map] at h
      have hh := mul_le_mul_of_nonneg_right (le_max_right 1 ((Fintype.card ι:ℝ)*D)) (norm_nonneg x)
      linarith
    · exact p.summable (hsub hx')
  · intro z hz
    have hterm (n : ℕ) : ‖p n (fun _ => z)‖ ≤ M*(1/2:ℝ)^n := by
      have h := (p n).le_opNorm (fun _ => z)
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
      refine h.trans ((mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg _) _)).trans ?_)
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hnorm z hz) _) hM
    have hg : Summable fun n : ℕ => M*(1/2:ℝ)^n :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left M
    have hs : Summable fun n => ‖p n (fun _ => z)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg
    change ‖∑' n, p n (fun _ => z)‖ ≤ _
    apply (norm_tsum_le_tsum_norm hs).trans
    apply (hs.tsum_le_tsum hterm hg).trans_eq
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]
    ring

/-- Unit-scale weak solution has a bounded holomorphic extension on a joint complex ball. -/
theorem exists_unit_holomorphic_solution :
    ∃ r K : ℝ, 0 < r ∧ r ≤ 1/8 ∧ 0 < K ∧
      ∀ (u l : EuclideanSpace ℝ ι → ℂ) (W : EuclideanSpace ℂ ι → ℂ),
      MemLp u 2 (volume.restrict (ball 0 1)) →
      MemLp l 2 (volume.restrict (ball 0 1)) →
      AnalyticOnNhd ℂ W (ball 0 1) →
      (∀ y ∈ ball 0 1, ‖W y‖ ≤ 1) →
      Set.EqOn l (fun x => W (realEmbed x)*u x) (ball 0 1) →
      HasWeakLaplacianIn (ball 0 1) u l →
      ∃ F : EuclideanSpace ℂ ι → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧
        (∀ᵐ x, x ∈ ball 0 r → u x = F (realEmbed x)) ∧
        ∀ z ∈ ball 0 r, ‖F z‖ ≤ K*l2NormOn (ball 0 1) u := by
  obtain ⟨A,D,hA,hD,hpde⟩ := exists_unit_analytic_derivative_solution (ι:=ι)
  obtain ⟨r,hr,hr8,hcomplex⟩ := exists_complexTaylor_extension (ι:=ι) D hD
  refine ⟨r,2*A,hr,hr8,by positivity,fun u l W hu hl hW hWn heq hw => ?_⟩
  obtain ⟨f,hf,hfae,hword⟩ := hpde u l W hu hl hW hWn heq hw
  obtain ⟨F,hF,hFreal,hFnorm⟩ := hcomplex f hf.smooth (A*l2NormOn (ball 0 1) u)
    (mul_nonneg hA.le (l2NormOn_nonneg _ _)) hword
  refine ⟨F,hF,?_,fun z hz => (hFnorm z hz).trans_eq (by ring)⟩
  filter_upwards [hfae] with x hx hx'
  rw [hFreal x hx']
  exact hx (ball_subset_ball (by linarith) hx')

end MolecularGround
