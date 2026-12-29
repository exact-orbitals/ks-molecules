module

public import MolecularGround.Fractional.TrimerTrialTails
public import MolecularGround.Recenter

/-! Common translation of the nuclei and all electrons preserves the
selected members and their trial cost, including the same spin labels. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {n : ℕ} {mol : Molecule}

def move (s : State mol n) (p : R3) : State (mol.recenter p) n :=
  State.of (fun σ x => s.ψ σ (x + diagonal p)) (fun σ q x => s.grad σ q (x + diagonal p))
    (fun σ => (s.hasH1Gradient σ).translate _) fun π σ => by
      have h := (measurePreserving_add_right volume (diagonal (n := n) p)).quasiMeasurePreserving.ae
        (s.antisymmetric π σ)
      simpa only [permute_add_diagonal] using h

lemma move_normalized (s : State mol n) (p : R3) (h : s.IsNormalized) :
    (move s p).IsNormalized := by
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  exact integral_add_right_eq_self (fun x => ‖s.ψ σ x‖^2) (diagonal p)

lemma move_energy (s : State mol n) (p : R3) : (move s p).energy = s.energy := by
  unfold State.energy
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [coulombEnergy_recenter]
  exact integral_add_right_eq_self (fun x => 1/2 * ∑ q, ‖s.grad σ q x‖^2 +
    mol.coulombEnergy x * ‖s.ψ σ x‖^2) (diagonal p)

lemma ground_move_le (mol : Molecule) (n : ℕ) (p : R3) :
    groundEnergy (mol.recenter p) n ≤ groundEnergy mol n := by
  refine le_iInf fun s => ?_
  rw [← move_energy s.1 p]
  exact iInf_le (fun t : {t : State (mol.recenter p) n // t.IsNormalized} => (t.1.energy : EReal))
    ⟨_,move_normalized s.1 p s.2⟩

lemma ground_move (mol : Molecule) (n : ℕ) (p : R3) :
    groundEnergy (mol.recenter p) n = groundEnergy mol n := by
  refine le_antisymm (ground_move_le _ _ _) ?_
  have h := ground_move_le (mol.recenter p) n (-p)
  have he : (mol.recenter p).recenter (-p) = mol := by
    cases mol
    simp [Molecule.recenter]
  rwa [he] at h

lemma move_ground (s : State mol n) (p : R3) (h : s.IsGround) : (move s p).IsGround :=
  ⟨move_normalized _ _ h.1,by rw [move_energy,h.2,ground_move]⟩

private lemma shift_ind (A : Set R3) (p y : R3) (f : R3 → ℝ) :
    ((fun z => z-p) ⁻¹' A).indicator f (y+p) = A.indicator (fun z => f (z+p)) y := by
  have he : y+p ∈ ((fun z => z-p) ⁻¹' A) ↔ y ∈ A := by rw [Set.mem_preimage];simp
  by_cases h : y ∈ A
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h)]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (he.not.mpr h)]

lemma move_region (s : State mol n) (p : R3) (A : Set R3) :
    (move s p).electronsIn A = s.electronsIn ((fun y => y-p) ⁻¹' A) := by
  unfold State.electronsIn
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [← integral_add_right_eq_self _ (diagonal p)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  simp_rw [pos_add_diagonal,shift_ind]
  rfl

lemma move_density (s : State mol (n+1)) (p : R3) :
    contactSectorVectorDensity (move s p) =ᵐ[volume] fun x => contactSectorVectorDensity s (x+p) := by
  refine (contactSectorVectorDensity_integrable _).ae_eq_of_forall_setIntegral_eq _ _
    ((contactSectorVectorDensity_integrable s).comp_add_right p) fun A hA _ => ?_
  rw [setIntegral_contactSectorVectorDensity _ hA,move_region,
    ← setIntegral_contactSectorVectorDensity _ (hA.preimage (by fun_prop)),
    ← integral_indicator (hA.preimage (by fun_prop)),← integral_indicator hA,
    ← integral_add_right_eq_self _ p]
  exact integral_congr_ae (ae_of_all _ fun x => shift_ind A p x _)

variable {D : ℝ} (g : EquilateralTrimer D) (p : R3)

def offset : EquilateralTrimer D where
  position i := g.position i - p
  injective := fun _ _ h => g.injective (sub_left_injective h)
  equilateral := fun i j e => (dist_sub_right _ _ _).trans (g.equilateral i j e)

lemma offset_reflect (x : R3) :
    (offset g p).reflect x + p = g.reflect (x+p) := by
  simp only [EquilateralTrimer.reflect,offset,sub_sub_sub_cancel_right]
  rw [show x - (g.position 1-p) = x+p-g.position 1 by abel]
  abel

lemma offset_config (x : Config n) :
    (offset g p).reflectConfig x + diagonal p = g.reflectConfig (x + diagonal p) := by
  ext q
  change pos ((offset g p).reflectConfig x + diagonal p) q.1 q.2 =
    pos (g.reflectConfig (x + diagonal p)) q.1 q.2
  rw [pos_add_diagonal]
  change ((offset g p).reflect (pos x q.1) + p) q.2 = (g.reflect (pos (x+diagonal p) q.1)) q.2
  rw [pos_add_diagonal,offset_reflect]

variable {g}

def PhysicalPair.shifted (P : PhysicalPair g) (p : R3) : PhysicalPair (offset g p) where
  neutral := move P.neutral p
  ion := move P.ion p
  hn := by
    have h := (measurePreserving_add_right volume (diagonal (n := 3) p)).quasiMeasurePreserving
    refine ⟨move_ground _ p P.hn.1,fun σ => h.ae (P.hn.2.1 σ),fun σ => ?_,
      fun σ hσ => h.ae (P.hn.2.2.2 σ hσ)⟩
    filter_upwards [h.ae (P.hn.2.2.1 σ)] with x hx
    change P.neutral.ψ σ ((offset g p).reflectConfig x + diagonal p) = _
    rw [offset_config]
    exact hx
  hi := by
    have h := (measurePreserving_add_right volume (diagonal (n := 2) p)).quasiMeasurePreserving
    exact ⟨move_ground _ p P.hi.1,fun σ hσ => h.ae (P.hi.2.1 σ hσ),h.ae P.hi.2.2⟩
  real_ion := fun σ x => P.real_ion σ _

theorem PhysicalPair.density_shifted (P : PhysicalPair g) (t : ℝ) :
    (P.shifted p).density t =ᵐ[volume] fun x => P.density t (x+p) := by
  filter_upwards [move_density P.neutral p,move_density P.ion p] with x hn hi
  exact congrArg₂ (fun a b : ℝ => (1-t)*a+t*b) hn hi

lemma offset_trial (g : EquilateralTrimer D) :
    bridgeTrialUnit (offset g p) = fun x => bridgeTrialUnit g (x+p) := by
  have h (x : R3) (j) : dist x ((offset g p).position j) = dist (x+p) (g.position j) := by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖x-(g.position j-p)‖ = _
    congr 1;abel
  funext x
  simp only [bridgeTrialUnit,bridgeTrialNumerator,h]

theorem PhysicalPair.cost_shifted (P : PhysicalPair g) (t : ℝ) :
    bridgeTrialCost (offset g p) ((P.shifted p).density t) = bridgeTrialCost g (P.density t) := by
  unfold bridgeTrialCost
  conv_rhs => rw [← integral_add_right_eq_self _ p]
  refine integral_congr_ae ?_
  filter_upwards [P.density_shifted p t] with x hx
  simp only [hx,offset_trial,partialDeriv,fderiv_comp_add_right]

end MolecularGround.Fractional.Trimer
