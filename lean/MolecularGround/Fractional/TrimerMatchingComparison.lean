module

public import MolecularGround.Fractional.TrimerMatchingBarrier
public import MolecularGround.Fractional.TrimerMatchingBoundary
public import MolecularGround.Fractional.TrimerTaggedErrorComparison

/-! Annular comparison for the physical spin-resolved reference. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer AtomicTrial AtomicProfile

variable {D : ℝ} (g : EquilateralTrimer D)

def matchingBand := {x | log D + 1/2 ≤ siteDistance g x ∧ siteDistance g x ≤ D^2}

def matchingInterior := {x | log D + 1/2 < siteDistance g x ∧ siteDistance g x < D^2}

lemma matchingBand_compact (hg : ∀ i, ‖g.position i‖ ≤ D) : IsCompact (matchingBand g) := by
  have hd := siteDistance_continuous g
  have hc : IsClosed (matchingBand g) :=
    (isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)
  apply (isCompact_closedBall (0:R3) (D^2+D)).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (siteDistance_radius g hg x).2.trans (add_le_add_left hx.2 _)

lemma matchingInterior_open : IsOpen (matchingInterior g) :=
  (isOpen_lt continuous_const (siteDistance_continuous g)).inter
    (isOpen_lt (siteDistance_continuous g) continuous_const)

lemma matchingInterior_subset : matchingInterior g ⊆ matchingBand g :=
  fun _ hx => ⟨hx.1.le,hx.2.le⟩

def MatchingData (P : PhysicalPair g) {K : ℝ} (T : AtomicTrial (D/8) K)
    (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
    (F : R3 → TaggedSpace 2) (A C : ℝ) : Prop :=
  ∃ (u l : R3 → TaggedSpace 2) (G : Fin 3 → R3 → TaggedSpace 2),
    HasH2Laplacian u G l ∧ Continuous u ∧
    (∀ x ∈ matchingBand g, u x = F x - T.matchingVector g v hv P.neutralRate x) ∧
    ∀ᵐ x, x ∈ matchingInterior g →
      2 * (neutralLocalPotential g P.neutral P.ion C x * ‖u x‖^2 -
        matchingSource g P.neutralRate A x * ‖u x‖) ≤ ⟪u x,l x⟫_ℝ

set_option maxHeartbeats 600000 in
theorem eventually_matching_compare {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      (∀ i, ‖g.position i‖ ≤ D) → ∀ (P : PhysicalPair g) {K : ℝ} (T : AtomicTrial (D/8) K),
      Accurate T A → ∀ F : R3 → TaggedSpace 2, Continuous F → F =ᵐ[volume] taggedFiber P.neutral →
      ∃ (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1),
        (∃ b : ℝ, |b| = 1 ∧ v = fun a => b • evenAssignmentAmplitude a) ∧
        (MatchingData g P T v hv F A C → ∀ x ∈ matchingBand g,
          ‖F x - T.matchingVector g v hv P.neutralRate x‖ ≤ B * taggedCorrection g P.neutralRate x) := by
  obtain ⟨I,hI,hi⟩ := eventually_matching_inner hA
  obtain ⟨O,hO,ho⟩ := eventually_matching_outer
  let B := max (matchingBudget A) (max I O)
  have hB : 0 < B := hO.trans_le ((le_max_right I O).trans (le_max_right _ _))
  refine ⟨B,hB,?_⟩
  filter_upwards [hi,ho,eventually_matchingBarrier (by positivity : 0 ≤ 2*C),
    eventually_rates (ε := 1) (by norm_num),tendsto_log_atTop.eventually
      (eventually_ge_atTop (32+4*C))] with D hi ho hb hk hl g hg P K T ht F hc hf
  obtain ⟨v,hv,hphase,hi⟩ := hi g P T ht F hc hf
  obtain ⟨hk,hE,_⟩ := hk g P
  refine ⟨v,hv,hphase,?_⟩
  rintro ⟨u,l,G,hu,huc,he,heq⟩
  have hj (x) (hx : x ∈ matchingBand g) : 1 < siteDistance g x := by linarith [hx.1]
  have hp (x) (hx : x ∈ matchingInterior g) : 0 < siteDistance g x :=
    zero_lt_one.trans (hj x (matchingInterior_subset g hx))
  have hr := (siteDistance_continuous g).continuousOn (s := matchingInterior g)
  have hv' : ContinuousOn (neutralLocalPotential g P.neutral P.ion C) (matchingInterior g) :=
    (continuousOn_const.sub (continuousOn_const.div hr fun x hx => (hp x hx).ne')).sub
      (continuousOn_const.div (hr.pow 2) fun x hx => pow_ne_zero _ (hp x hx).ne')
  have hVp (x) (hx : x ∈ matchingInterior g) : 0 < neutralLocalPotential g P.neutral P.ion C x := by
    have hx₁ := hx.1
    have hd : 32 ≤ siteDistance g x := by linarith
    have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) hd
    have h₂ : 2*C/siteDistance g x^2 ≤ 1/siteDistance g x := by
      have hxp := hp x hx
      rw [div_le_div_iff₀ (by positivity) hxp]
      nlinarith
    unfold neutralLocalPotential
    rw [← hE]
    nlinarith
  let b := B • clippedTagged g P.neutralRate
  have hbs : ContDiffOn ℝ ∞ b (matchingInterior g) := fun x hx =>
    ((clippedTagged_smooth g (κ := P.neutralRate)
      (hj x (matchingInterior_subset g hx))).const_smul B).contDiffWithinAt
  have hbh (x) (hx : x ∈ matchingInterior g) :
      matchingSource g P.neutralRate A x ≤ -(Δ b x)/2 +
        neutralLocalPotential g P.neutral P.ion C x * b x := by
    unfold neutralLocalPotential
    rw [← hE]
    exact hb g hk (le_max_left _ _) x hx.1.le
  have hbd (x) (hx : x ∈ matchingBand g) (hn : x ∉ matchingInterior g) : ‖u x‖ ≤ b x := by
    change ‖u x‖ ≤ B * clippedTagged g P.neutralRate x
    rw [he x hx,clippedTagged_eq g (hj x hx).le]
    have h₀ := taggedCorrection_nonneg (κ := P.neutralRate) g (by linarith)
      (show log D ≤ siteDistance g x by linarith [hx.1])
    rcases lt_or_eq_of_le hx.1 with h|h
    · have h' : D^2 ≤ siteDistance g x := le_of_not_gt fun hh => hn ⟨h,hh⟩
      exact (ho g hg P T v hv F hc hf x h').trans (mul_le_mul_of_nonneg_right
        ((le_max_right I O).trans (le_max_right _ _)) h₀)
    · exact (hi x h.symm).trans (mul_le_mul_of_nonneg_right
        ((le_max_left I O).trans (le_max_right _ _)) h₀)
  have h := taggedError_compare_compact (matchingBand_compact g hg) (matchingInterior_open g)
    (matchingInterior_subset g) hu huc hv' hVp
    (fun x hx => (matchingSource_continuousAt g (hp x hx)).continuousWithinAt)
    (fun x hx => matchingSource_nonneg g (hp x hx)) heq
    ((clippedTagged_continuous g P.neutralRate).const_smul B) hbs hbh hbd
  intro x hx
  rw [← he x hx,← clippedTagged_eq g (hj x hx).le]
  exact h x hx

end MolecularGround.Fractional.ReciprocalCrossing
