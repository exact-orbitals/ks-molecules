module
public import MolecularGround.Analysis.UnitHolomorphicExtension
public import MolecularGround.Analysis.AffineBallScaling
open MeasureTheory Metric Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quantitative elliptic analytic regularity on a joint complex Euclidean ball.
The constants depend solely on the finite real dimension; the input is a
local distributional L² solution.  The coefficient is analytic on the complex ball
and bounded by the inverse square of its radius. -/
theorem exists_quantitative_holomorphic_solution :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 < C ∧
      ∀ (z : EuclideanSpace ℝ ι) (s : ℝ), 0 < s →
      ∀ (u l : EuclideanSpace ℝ ι → ℂ) (W : EuclideanSpace ℂ ι → ℂ),
      MemLp u 2 (volume.restrict (ball z s)) →
      MemLp l 2 (volume.restrict (ball z s)) →
      AnalyticOnNhd ℂ W (ball (realEmbed z) s) →
      (∀ y ∈ ball (realEmbed z) s, ‖W y‖ ≤ 1/s^2) →
      Set.EqOn l (fun x => W (realEmbed x)*u x) (ball z s) →
      HasWeakLaplacianIn (ball z s) u l →
      ∃ F : EuclideanSpace ℂ ι → ℂ, AnalyticOnNhd ℂ F (ball (realEmbed z) (c*s)) ∧
        (∀ᵐ x, x ∈ ball z (c*s) → u x = F (realEmbed x)) ∧
        ∀ y ∈ ball (realEmbed z) (c*s), ‖F y‖ ≤
          C*s^(-(Fintype.card ι:ℝ)/2)*l2NormOn (ball z s) u := by
  obtain ⟨r,K,hr,hr8,hK,hunit⟩ := exists_unit_holomorphic_solution (ι:=ι)
  let d : ℝ := Fintype.card ι
  let C := K*2^(d/2)
  refine ⟨r/2,C,by positivity,by linarith,by positivity,
    fun z s hs u l W hu hl hW hWnorm heq hw => ?_⟩
  let t := s/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t < s := by dsimp [t]; linarith
  let Wr := fun x : EuclideanSpace ℝ ι => W (realEmbed x)
  have hWr : ContDiffOn ℝ ∞ Wr (ball z s) := by
    have h := (hW.contDiffOn isOpen_ball.uniqueDiffOn : ContDiffOn ℂ ∞ W (ball (realEmbed z) s)).restrict_scalars ℝ
    exact h.comp ((realEmbed : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℂ ι).toContinuousLinearMap.contDiff.contDiffOn)
      (fun x hx => realEmbed_ball hx)
  obtain ⟨U,hU,hUae,hUpde⟩ := exists_classical_local_solution_ball hu hl hWr heq hw
  obtain ⟨K₀,hK₀,hcut⟩ := exists_quantitative_ball_cutoff (ι:=ι)
  obtain ⟨a,ha,has,ha1,haone,-⟩ := hcut z t s ht.le hts
  let f := fun x => a x • U x
  have hf : IsTest f := ha.smul_of_contDiffOn isOpen_ball has hU
  have hfU : Set.EqOn f U (ball z t) := fun x hx => by simp [f,haone x (ball_subset_closedBall hx)]
  have hfpde : Set.EqOn (Δ f) (fun x => Wr x*f x) (ball z t) := by
    intro x hx
    have hfu : f =ᶠ[𝓝 x] U := by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hfU hy
    change Δ f x = Wr x*f x
    rw [(InnerProductSpace.laplacian_congr_nhds hfu).eq_of_nhds,hfU hx]
    exact hUpde x (ball_subset_ball hts.le hx)
  have hfae : ∀ᵐ x, x ∈ ball z t → u x = f x := by
    filter_upwards [hUae] with x hx hx'
    rw [hfU hx']
    exact hx (ball_subset_ball hts.le hx')
  let g := fun x : EuclideanSpace ℝ ι => f (z+t•x)
  have hscale : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => t•y) := by
    change ContDiff ℝ ∞ ⇑(t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
    exact ContinuousLinearMap.contDiff _
  have haffr : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι => z+t•y) := contDiff_const.add hscale
  have hg : IsTest g := ⟨hf.smooth.comp haffr,
    hf.compact.comp_homeomorph (ballAffine z t ht.ne')⟩
  let W₀ := fun y : EuclideanSpace ℂ ι => (t:ℂ)^2 * W (realEmbed z+(t:ℂ)•y)
  have hcb (y : EuclideanSpace ℂ ι) (hy : y ∈ ball 0 1) :
      realEmbed z+(t:ℂ)•y ∈ ball (realEmbed z) s := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_lt_of_lt_one_right ht (by simpa [mem_ball,dist_zero_right] using hy)).trans hts
  have hW₀ : AnalyticOnNhd ℂ W₀ (ball 0 1) := by
    have haff0 : AnalyticOnNhd ℂ (fun y : EuclideanSpace ℂ ι => (t:ℂ)•y) (ball 0 1) := by
      change AnalyticOnNhd ℂ ((t:ℂ) • (fun y : EuclideanSpace ℂ ι => y)) (ball 0 1)
      exact analyticOnNhd_id.const_smul
    have haff : AnalyticOnNhd ℂ (fun y : EuclideanSpace ℂ ι => realEmbed z+(t:ℂ)•y) (ball 0 1) :=
      analyticOnNhd_const.add haff0
    exact analyticOnNhd_const.mul (hW.comp haff hcb)
  have hW₀n (y : EuclideanSpace ℂ ι) (hy : y ∈ ball 0 1) : ‖W₀ y‖ ≤ 1 := by
    dsimp [W₀]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left (hWnorm _ (hcb y hy)) (sq_nonneg t)).trans
    dsimp [t]
    field_simp <;> norm_num
  have hgb (x : EuclideanSpace ℝ ι) (hx : x ∈ ball 0 1) : z+t•x ∈ ball z t := by
    have h : ballAffine z t ht.ne' x ∈ ball z t := by
      change x ∈ (ballAffine z t ht.ne') ⁻¹' ball z t
      rw [ballAffine_preimage_ball z ht]; exact hx
    simpa using h
  have hgpde : Set.EqOn (Δ g) (fun x => W₀ (realEmbed x)*g x) (ball 0 1) := by
    intro x hx
    change Δ g x = W₀ (realEmbed x)*g x
    rw [laplacian_comp_ballAffine hf.smooth,hfpde (hgb x hx)]
    have he : realEmbed (z+t•x) = realEmbed z+(t:ℂ)•realEmbed x := by
      ext i
      simp [realEmbed_apply,Complex.real_smul]
    simp [Wr,W₀,g,he,Complex.real_smul,mul_assoc]
  have hgmem : MemLp g 2 (volume.restrict (ball 0 1)) :=
    hg.memLp.restrict _
  have hlmem : MemLp (Δ g) 2 (volume.restrict (ball 0 1)) :=
    hg.laplacian.memLp.restrict _
  have hweak : HasWeakLaplacianIn (ball 0 1) g (Δ g) := fun η hη _ => hg.hasH2Laplacian_of_compact.weak η hη
  obtain ⟨G,hG,hGae,hGnorm⟩ := hunit g (Δ g) W₀ hgmem hlmem hW₀ hW₀n hgpde hweak
  let F := fun y : EuclideanSpace ℂ ι => G ((t:ℂ)⁻¹ • (y-realEmbed z))
  have hcr (y : EuclideanSpace ℂ ι) (hy : y ∈ ball (realEmbed z) (r/2*s)) :
      (t:ℂ)⁻¹ • (y-realEmbed z) ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    rw [mem_ball,dist_eq_norm] at hy
    apply (inv_mul_lt_iff₀ ht).2
    dsimp [t]
    convert hy using 1 <;> ring
  have hF : AnalyticOnNhd ℂ F (ball (realEmbed z) (r/2*s)) := by
    have haff : AnalyticOnNhd ℂ (fun y : EuclideanSpace ℂ ι => (t:ℂ)⁻¹ • (y-realEmbed z))
        (ball (realEmbed z) (r/2*s)) := by
      change AnalyticOnNhd ℂ ((t:ℂ)⁻¹ • (fun y : EuclideanSpace ℂ ι => y-realEmbed z)) _
      exact (analyticOnNhd_id.sub analyticOnNhd_const).const_smul
    exact hG.comp haff hcr
  have hnorm : l2NormOn (ball (0:EuclideanSpace ℝ ι) 1) g ≤
      (2^(d/2)*s^(-d/2))*l2NormOn (ball z s) u := by
    rw [ballAffine_l2Norm z ht hf.smooth.continuous]
    have he : l2NormOn (ball z t) f = l2NormOn (ball z t) u := by
      unfold l2NormOn
      rw [eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2
        (hfae.mono fun x hx hx' => (hx hx').symm))]
    rw [he]
    have hc : t^(-d/2) = 2^(d/2)*s^(-d/2) := by
      dsimp [t]
      rw [Real.div_rpow hs.le (by norm_num),show -d/2 = -(d/2) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      field_simp
    change t^(-d/2)*l2NormOn (ball z t) u ≤ _
    rw [hc]
    exact mul_le_mul_of_nonneg_left (l2NormOn_mono (ball_subset_ball hts.le) hu) (by positivity)
  refine ⟨F,hF,?_,fun y hy => ?_⟩
  · have hh := (ballAffine_inverse_quasi z ht).ae hGae
    filter_upwards [hfae,hh] with x hx hGx hx'
    have hxT : x ∈ ball z t := ball_subset_ball (by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right hr8 hs.le]) hx'
    rw [hx hxT]
    let y := (ballAffine z t ht.ne').symm x
    have hy : y ∈ ball 0 r := by
      dsimp [y]
      rw [ballAffine_symm_apply,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)]
      have hxx := mem_ball.1 hx'
      rw [dist_eq_norm] at hxx
      apply (inv_mul_lt_iff₀ ht).2
      dsimp [t]; convert hxx using 1 <;> ring
    have hGy := hGx hy
    change g y = G (realEmbed y) at hGy
    have hxy : z+t•y=x := by simpa [y] using (ballAffine z t ht.ne').apply_symm_apply x
    have hreal : realEmbed y = (t:ℂ)⁻¹ • (realEmbed x-realEmbed z) := by
      dsimp [y]
      rw [ballAffine_symm_apply]
      ext i
      simp [realEmbed_apply,Complex.real_smul]
    change f x = G ((t:ℂ)⁻¹ • (realEmbed x-realEmbed z))
    rw [← hreal,← hGy]
    exact congrArg f hxy.symm
  · change ‖G ((t:ℂ)⁻¹ • (y-realEmbed z))‖ ≤ _
    exact (hGnorm _ (hcr y hy)).trans ((mul_le_mul_of_nonneg_left hnorm hK.le).trans_eq (by dsimp [C,d]; ring))

end MolecularGround
