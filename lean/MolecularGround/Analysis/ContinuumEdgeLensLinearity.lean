module
public import MolecularGround.Analysis.ContinuumEdgeLocal
public import MolecularGround.Analysis.ContinuumAnnulusUniformJoint
public import MolecularGround.Analysis.ContinuumAnalyticLineIdentity
open MeasureTheory Filter Set Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLogSector_convex (a b β : ℝ) : Convex ℝ (continuumLogSector a b β) := by
  intro z hz w hw p q hp hq hpq
  obtain ⟨hz1,hz2,hz3,hz4⟩ := hz
  obtain ⟨hw1,hw2,hw3,hw4⟩ := hw
  change a<(p • z+q • w).re ∧ (p • z+q • w).re<b ∧
    min 0 β≤(p • z+q • w).im ∧ (p • z+q • w).im≤ max 0 β
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have h1 := mul_nonneg hp (sub_nonneg.mpr (le_of_lt hz1))
  have h2 := mul_nonneg hq (sub_nonneg.mpr (le_of_lt hw1))
  have h3 := mul_nonneg hp (sub_nonneg.mpr (le_of_lt hz2))
  have h4 := mul_nonneg hq (sub_nonneg.mpr (le_of_lt hw2))
  have h5 := mul_nonneg hp (sub_nonneg.mpr hz3)
  have h6 := mul_nonneg hq (sub_nonneg.mpr hw3)
  have h7 := mul_nonneg hp (sub_nonneg.mpr hz4)
  have h8 := mul_nonneg hq (sub_nonneg.mpr hw4)
  have hstrict1 : 0<p*(z.re-a)+q*(w.re-a) := by
    by_cases h : 0<p
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr hz1)) h2
    · have hq' : 0<q := by linarith
      exact add_pos_of_nonneg_of_pos h1 (mul_pos hq' (sub_pos.mpr hw1))
  have hstrict2 : 0<p*(b-z.re)+q*(b-w.re) := by
    by_cases h : 0<p
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr hz2)) h4
    · have hq' : 0<q := by linarith
      exact add_pos_of_nonneg_of_pos h3 (mul_pos hq' (sub_pos.mpr hw2))
  constructor
  · nlinarith [congrArg (fun x=>a*x) hpq]
  constructor
  · nlinarith [congrArg (fun x=>b*x) hpq]
  constructor
  · nlinarith [congrArg (fun x=>min 0 β*x) hpq]
  · nlinarith [congrArg (fun x=>max 0 β*x) hpq]

theorem continuumLogSector_linear_identity (a b β : ℝ) (hab : a<b)
    (F G H : ℂ→ℂ) (hF : AnalyticOnNhd ℂ F (continuumLogSector a b β))
    (hG : AnalyticOnNhd ℂ G (continuumLogSector a b β))
    (hH : AnalyticOnNhd ℂ H (continuumLogSector a b β))
    (hreal : ∀ t : ℝ,a<t → t<b → H t=F t-G t) :
    EqOn H (fun z=>F z-G z) (continuumLogSector a b β) := by
  let x := (a+b)/2
  have hx : (x:ℂ)∈continuumLogSector a b β := by
    change a<x ∧ x<b ∧ min 0 β≤0 ∧ 0≤ max 0 β
    exact ⟨by unfold x;linarith,by unfold x;linarith,min_le_left _ _,le_max_left _ _⟩
  have ht : ∀ᶠ t : ℝ in 𝓝 0,H ((x:ℂ)+(t:ℂ) • (1:ℂ))=
      F ((x:ℂ)+(t:ℂ) • (1:ℂ))-G ((x:ℂ)+(t:ℂ) • (1:ℂ)) := by
    have hopen : ∀ᶠ t : ℝ in 𝓝 0,a<x+t ∧ x+t<b := by
      exact ((isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds
        (show x+0∈Ioo a b by unfold x;constructor <;> linarith))
    filter_upwards [hopen] with t ht
    simpa [smul_eq_mul,←Complex.ofReal_add] using hreal (x+t) ht.1 ht.2
  have hi := continuumAnalytic_line_identity (continuumLogSector_convex a b β) hH (fun z hz=>(hF z hz).sub (hG z hz))
    (x:ℂ) (1:ℂ) hx ht
  intro z hz
  have h : (x:ℂ)+(z-x) • (1:ℂ)=z := by simp [smul_eq_mul]
  simpa only [h,Pi.sub_apply] using hi (z-x) (by rwa [h])

end MolecularGround
