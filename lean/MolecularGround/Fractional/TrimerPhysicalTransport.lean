module

public import MolecularGround.Fractional.TrimerTrialRecenter
public import MolecularGround.Fractional.TrimerCenteredFrame
public import MolecularGround.Analysis.CurvePieces
import all MolecularGround.Fractional.TrimerMirrorGround

/-! Transport of a selected physical pair from the centered trimer to any labeled frame. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {n : ℕ} {mol : Molecule} (L : R3 ≃ₗᵢ[ℝ] R3)

def turnState (s : State mol n) : State (mol.turn L) n :=
  State.of (fun σ x => s.ψ σ ((turn L).symm x))
    (fun σ i x => ∑ j, (turn L).symm (EuclideanSpace.single i 1) j •
        s.grad σ j ((turn L).symm x))
    (fun σ => (s.hasH1Gradient σ).comp_isometry _) fun π σ =>
      (turn L).symm.measurePreserving.quasiMeasurePreserving.ae (s.antisymmetric π σ)

lemma turn_normalized (s : State mol n) (h : s.IsNormalized) : (turnState L s).IsNormalized := by
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  exact (turn L).symm.measurePreserving.integral_comp (turn L).symm.toHomeomorph.measurableEmbedding
    (fun x => ‖s.ψ σ x‖^2)

lemma turn_energy (s : State mol n) : (turnState L s).energy = s.energy := by
  unfold State.energy
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs => rw [← (turn L).measurePreserving.integral_comp (turn L).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [turnState,State.of,LinearIsometryEquiv.symm_apply_apply,coulombEnergy_turn]
  rw [EquilateralTrimer.rotate_sq (turn L).symm (fun j => s.grad σ j x)]

lemma ground_turn_le (mol : Molecule) (n : ℕ) :
    groundEnergy (mol.turn L) n ≤ groundEnergy mol n := by
  refine le_iInf fun s => ?_
  rw [← turn_energy L s.1]
  exact iInf_le (fun t : {t : State (mol.turn L) n // t.IsNormalized} => (t.1.energy : EReal))
    ⟨_,turn_normalized L s.1 s.2⟩

lemma ground_turn (mol : Molecule) (n : ℕ) :
    groundEnergy (mol.turn L) n = groundEnergy mol n := by
  refine le_antisymm (ground_turn_le _ _ _) ?_
  have h := ground_turn_le L.symm (mol.turn L) n
  have he : (mol.turn L).turn L.symm = mol := by
    cases mol
    simp [Molecule.turn]
  rwa [he] at h

lemma turn_ground (s : State mol n) (h : s.IsGround) : (turnState L s).IsGround :=
  ⟨turn_normalized _ _ h.1,by rw [turn_energy,h.2,ground_turn]⟩

lemma turn_density (s : State mol (n+1)) :
    contactSectorVectorDensity (turnState L s) =ᵐ[volume] fun x =>
      contactSectorVectorDensity s (L.symm x) := by
  refine (contactSectorVectorDensity_integrable _).ae_eq_of_forall_setIntegral_eq _ _
    (L.symm.measurePreserving.integrable_comp_of_integrable (contactSectorVectorDensity_integrable s))
    fun A hA _ => ?_
  have ha : L.symm ⁻¹' (L ⁻¹' A) = A := by ext x;simp
  have hi := L.symm.measurePreserving.setIntegral_preimage_emb L.symm.toHomeomorph.measurableEmbedding
    (contactSectorVectorDensity s) (L ⁻¹' A)
  rw [ha] at hi
  refine Eq.trans ?_ hi.symm
  rw [setIntegral_contactSectorVectorDensity _ hA,
    setIntegral_contactSectorVectorDensity _ (hA.preimage L.continuous.measurable)]
  unfold State.electronsIn
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs => rw [← (turn L).measurePreserving.integral_comp (turn L).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [turnState,State.of,pos_turn,LinearIsometryEquiv.symm_apply_apply]
  rfl

variable {D : ℝ} (g : EquilateralTrimer D)

def turnedPair : EquilateralTrimer D where
  position i := L (g.position i)
  injective := L.injective.comp g.injective
  equilateral := fun i j h => (L.dist_map _ _).trans (g.equilateral i j h)

lemma turned_reflect (x : R3) : (turnedPair L g).reflect (L x) = L (g.reflect x) := by
  simp only [EquilateralTrimer.reflect,turnedPair,← map_sub,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map]
  rw [map_sub L x,map_smul]

lemma turned_config (x : Config n) :
    (turn L).symm ((turnedPair L g).reflectConfig x) = g.reflectConfig ((turn L).symm x) := by
  ext q
  change L.symm ((turnedPair L g).reflect (pos x q.1)) q.2 =
    g.reflect (L.symm (pos x q.1)) q.2
  exact congrArg (fun y : R3 => y q.2) (L.symm_apply_eq.mpr
    (by rw [← turned_reflect,L.apply_symm_apply]))

variable {g}

def PhysicalPair.turned (P : PhysicalPair g) : PhysicalPair (turnedPair L g) where
  neutral := turnState L P.neutral
  ion := turnState L P.ion
  hn := by
    have h := (turn (k := 3) L).symm.measurePreserving.quasiMeasurePreserving
    refine ⟨turn_ground L _ P.hn.1,fun σ => h.ae (P.hn.2.1 σ),fun σ => ?_,
      fun σ hσ => h.ae (P.hn.2.2.2 σ hσ)⟩
    filter_upwards [h.ae (P.hn.2.2.1 σ)] with x hx
    change P.neutral.ψ σ ((turn L).symm ((turnedPair L g).reflectConfig x)) = _
    rw [turned_config]
    exact hx
  hi := by
    have h := (turn (k := 2) L).symm.measurePreserving.quasiMeasurePreserving
    exact ⟨turn_ground L _ P.hi.1,fun σ hσ => h.ae (P.hi.2.1 σ hσ),h.ae P.hi.2.2⟩
  real_ion := fun σ x => P.real_ion σ _

theorem PhysicalPair.density_turned (P : PhysicalPair g) (t : ℝ) :
    (P.turned L).density t =ᵐ[volume] fun x => P.density t (L.symm x) := by
  filter_upwards [turn_density L P.neutral,turn_density L P.ion] with x hn hi
  exact congrArg₂ (fun a b : ℝ => (1-t)*a+t*b) hn hi

theorem exists_centered_transport (g : EquilateralTrimer D) (hd : 0 < D) :
    ∃ (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) (G : EquilateralTrimer D),
      G.position = EquilateralTrimer.centeredVertices D ∧
      (∀ i, g.position i = p + L (G.position i)) ∧
      ∀ P : PhysicalPair G, ∃ Q : PhysicalPair g,
        ∀ t : ℝ, (fun x => Q.density t (p + L x)) =ᵐ[volume] P.density t := by
  obtain ⟨L,hL⟩ := g.exists_centeredFrame hd
  let p := (1/3:ℝ) • (g.position 0 + g.position 1 + g.position 2)
  let G := turnedPair L.symm (offset g p)
  have hG : G.position = EquilateralTrimer.centeredVertices D := by
    funext i
    change L.symm (g.position i - p) = _
    rw [hL i,show ∀ x : R3, p+x-p=x by intros;abel,L.symm_apply_apply]
  refine ⟨L,p,G,hG,by rw [hG];exact hL,fun P => ?_⟩
  have he : offset (turnedPair L G) (-p) = g := by
    have hp : (offset (turnedPair L G) (-p)).position = g.position := by
      funext i
      change L (G.position i) - -p = g.position i
      rw [hG,hL i,sub_neg_eq_add,add_comm]
    exact (show ∀ a b : EquilateralTrimer D, a.position = b.position → a=b from by
      rintro ⟨a,_,_⟩ ⟨b,_,_⟩ (h : a = b);cases h;rfl) _ _ hp
  rw [← he]
  refine ⟨(P.turned L).shifted (-p),fun t => ?_⟩
  have hm := (measurePreserving_add_left volume p).comp L.measurePreserving
  filter_upwards [hm.quasiMeasurePreserving.ae ((P.turned L).density_shifted (-p) t),
    L.measurePreserving.quasiMeasurePreserving.ae (P.density_turned L t)] with x hx hy
  simp only [Function.comp_apply,show ∀ x : R3, p+x+ -p = x by intros;abel,LinearIsometryEquiv.symm_apply_apply] at hx hy
  exact hx.trans hy

end MolecularGround.Fractional.Trimer
