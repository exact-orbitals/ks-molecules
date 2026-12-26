module
public import MolecularGround.Proofs.Contacts
public import MolecularGround.Analysis.ScalarFullSupport
open Filter Topology Set
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
variable {n : ℕ}

def scalarNormalize (x : Config n) : Config n := ‖x‖⁻¹ • x

lemma scalarNormalize_norm {x : Config n} (hx : x ≠ 0) :
    ‖scalarNormalize x‖ = 1 := by
  unfold scalarNormalize
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma scalarNormalize_continuousAt {x : Config n} (hx : x ≠ 0) :
    ContinuousAt scalarNormalize x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

lemma scalarNormalize_fullSupport {x : Config n} (hn : 1 ≤ n) (hx : x ∈ scalarFullSupport n) :
    scalarNormalize x ∈ scalarFullSupport n := by
  intro j
  unfold scalarNormalize
  rw [pos_smul]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (scalarFullSupport_ne_zero hn hx))) (hx j)

/-- Any full-support contact persists in a neighborhood of the
unnormalized direction. This uses exactly the D2 contact theorem. -/
lemma scalar_fullContact_near {U : Set (Config n)} (hU : IsExponentDomain U)
    (hn : 1 ≤ n) {x : Config n} (hx : x ∈ scalarFullSupport n)
    (hcontact : Touches U 0 (scalarNormalize x)) :
    ∀ᶠ y in 𝓝 x, Touches U 0 (scalarNormalize y) := by
  obtain ⟨ε,hε,hclose⟩ := hU.exists_contact_near hcontact
  have hx0 := scalarFullSupport_ne_zero hn hx
  have hC := scalarNormalize_continuousAt hx0
  have hnear := hC.eventually_mem (Metric.ball_mem_nhds (scalarNormalize x) hε)
  have hfull := (scalarFullSupport_open n).mem_nhds hx
  filter_upwards [hnear,hfull] with y hy hy'
  apply hclose (scalarNormalize y) (scalarNormalize_norm (scalarFullSupport_ne_zero hn hy'))
  · simpa [Metric.mem_ball,dist_eq_norm] using hy
  · intro j hj
    exact False.elim ((scalarNormalize_fullSupport hn hx j) hj)

/-- Connected propagation: if one direction has every electron moving,
then every full-support direction is a contact. In particular an open
patch with one arbitrarily slow but nonzero block is available. -/
lemma scalar_fullContact_all {U : Set (Config n)} (hU : IsExponentDomain U)
    (hn : 1 ≤ n) {ω : Config n} (hω : Touches U 0 ω)
    (hωfull : ω ∈ scalarFullSupport n) :
    ∀ x ∈ scalarFullSupport n, Touches U 0 (scalarNormalize x) := by
  let K := scalarFullSupport n
  let V : Set (Config n) :=
    K ∩ {x | ∀ᶠ y in 𝓝 x, Touches U 0 (scalarNormalize y)}
  have hV : IsOpen V := (scalarFullSupport_open n).inter isOpen_setOfPred_eventually_nhds
  have hω' : Touches U 0 (scalarNormalize ω) := by
    simpa [scalarNormalize,hω.1] using hω
  have hne : (K ∩ V).Nonempty :=
    ⟨ω,hωfull, hωfull, scalar_fullContact_near hU hn hωfull hω'⟩
  have hclosed : IsClosed {x : Config n | Touches U 0 x} := IsExponentDomain.isClosed_contacts hU.isOpen
  have hcv : closure V ∩ K ⊆ V := by
    intro x hx
    have hx0 := scalarFullSupport_ne_zero hn hx.2
    have hc : Touches U 0 (scalarNormalize x) := by
      by_contra hnc
      have hn' : ∀ᶠ y in 𝓝 x, ¬ Touches U 0 (scalarNormalize y) :=
        (scalarNormalize_continuousAt hx0).eventually_mem (hclosed.isOpen_compl.mem_nhds hnc)
      obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.1 hx.1).and_eventually hn').exists
      exact hy' hy.2.self_of_nhds
    exact ⟨hx.2,scalar_fullContact_near hU hn hx.2 hc⟩
  have hKV : K ⊆ V :=
    (scalarFullSupport_pathConnected n).isConnected.isPreconnected.subset_of_closure_inter_subset hV hne hcv
  exact fun x hx => (hKV hx).2.self_of_nhds

end MolecularGround
