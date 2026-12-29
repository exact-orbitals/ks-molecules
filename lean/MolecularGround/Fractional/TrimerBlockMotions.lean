module

public import MolecularGround.Fractional.TrimerSixModes
public import MolecularGround.Fractional.TrimerRadialGap

/-! Spatial and electron motions preserving the low spectral subspace. -/

open MeasureTheory
open scoped InnerProductSpace Laplacian CStarAlgebra

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

private lemma h2_translate {u l : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ}
    (h : HasH2Laplacian u du l) (a : Config 3) :
    HasH2Laplacian (fun x => u (x+a)) (fun i x => du i (x+a)) (fun x => l (x+a)) := by
  refine ⟨h.hasH1Gradient.translate a, memLp_translate h.memLp_laplacian a, fun η hη => ?_⟩
  have h1 := h.weak _ (hη.translate (-a))
  rw [← integral_add_right_eq_self _ a,
    ← integral_add_right_eq_self (fun x => η (x + -a) • l x) a] at h1
  simpa [laplacian_translate,add_assoc] using h1

structure Motion (mol : Molecule) where
  act : Config 3 → Config 3
  mp : MeasurePreserving act
  coulomb : ∀ x, mol.coulombEnergy (act x) = mol.coulombEnergy x
  h2 : ∀ {u l : Config 3 → ℂ} {du : Fin 3 × Fin 3 → Config 3 → ℂ},
    HasH2Laplacian u du l → ∃ d, HasH2Laplacian (u ∘ act) d (l ∘ act)

namespace Motion

variable {mol : Molecule} (S : Motion mol)

def affine (act : Config 3 → Config 3) (T : Config 3 ≃ₗᵢ[ℝ] Config 3)
    (a : Config 3) (ht : ∀ x, act x = T x + a)
    (hc : ∀ x, mol.coulombEnergy (act x) = mol.coulombEnergy x) : Motion mol where
  act := act
  mp := by
    rw [show act = (fun y => y+a) ∘ T from funext ht]
    exact (measurePreserving_add_right _ _).comp T.measurePreserving
  coulomb := hc
  h2 h := by
    simp only [Function.comp_def,ht]
    exact ⟨_,(h2_translate h a).comp_isometry T⟩

def comp (U : Motion mol) : Motion mol where
  act := S.act ∘ U.act
  mp := S.mp.comp U.mp
  coulomb x := (S.coulomb _).trans (U.coulomb x)
  h2 h := by
    obtain ⟨_,hh⟩ := S.h2 h
    exact U.h2 hh

def electrons (mol : Molecule) (π : Equiv.Perm (Fin 3)) : Motion mol :=
  affine (permute π) (permuteL π) 0 (fun x => by simp [permuteL_apply]) (fun x => by
    have h := coulombEnergy_sub_staying mol (permDivision π) x
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, neg_zero, add_zero,
      mul_zero, sub_eq_zero] at h
    exact h.symm)

def pull : HeatSpace →ₗᵢ[ℂ] HeatSpace := Lp.compMeasurePreservingₗᵢ ℂ _ S.mp

lemma pull_ae (v : HeatSpace) : S.pull v =ᵐ[volume] ⇑v ∘ S.act :=
  Lp.coeFn_compMeasurePreserving v S.mp

theorem commutes (H : HeatResolvent mol) (x : HeatSpace) :
    H.B (S.pull x) = S.pull (H.B x) := by
  obtain ⟨d,l,hu,he⟩ := H.solves x
  obtain ⟨_,h⟩ := S.h2 hu
  refine H.inverse (S.pull_ae (H.B x)) h ?_
  filter_upwards [S.pull_ae x] with y hy
  rw [hy,Function.comp_apply,← he]
  simp only [Molecule.shifted, Function.comp_apply,S.coulomb]

private lemma positive_commute {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (B U : X →L[ℂ] X) (a : ℝ) (h : Commute B U) :
    Commute (LowSpectrum.positivePart B a) U := by
  have h' : Commute (LowSpectrum.polynomial B a) U := by
    unfold LowSpectrum.polynomial Commute SemiconjBy
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,(h.mul_left h).eq,h.eq]
  exact h'.cfcₙ_real _

lemma preserves (H : HeatResolvent mol) (a : ℝ) {x : HeatSpace}
    (hx : x ∈ LowSpectrum.low H.B a) : S.pull x ∈ LowSpectrum.low H.B a := by
  obtain ⟨y,rfl⟩ := hx
  have h : Commute H.B S.pull.toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun v => S.commutes H v)
  exact ⟨S.pull y,DFunLike.congr_fun (positive_commute _ _ a h).eq y⟩

end Motion


variable {D : ℝ} (g : EquilateralTrimer D)

namespace Motion

def mirrorLinear : R3 ≃ₗᵢ[ℝ] R3 :=
  (ℝ ∙ (g.position 2 - g.position 1))ᗮ.reflection

lemma reflect_affine (x : R3) : g.reflect x =
    mirrorLinear g (x - g.position 1) + g.position 2 := by
  unfold EquilateralTrimer.reflect mirrorLinear
  dsimp only
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm, two_smul, sub_smul, one_smul, mul_div_assoc, two_mul, add_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  abel_nf

lemma reflect_linear (x : Config 3) :
    g.reflectConfig x = turn (mirrorLinear g) x + diagonal (g.reflect 0) := by
  apply ext_pos
  intro i
  rw [pos_add_diagonal,pos_turn]
  change g.reflect (pos x i) = _
  rw [reflect_affine,reflect_affine,zero_sub,map_neg,map_sub,sub_eq_add_neg,add_assoc]

def mirror : Motion g.molecule := affine g.reflectConfig (turn (mirrorLinear g))
  (diagonal (g.reflect 0)) (reflect_linear g) g.reflect_coulomb

def other : Motion g.molecule :=
  affine g.otherMirror.reflectConfig (turn (mirrorLinear g.otherMirror))
    (diagonal (g.otherMirror.reflect 0)) (reflect_linear g.otherMirror) (by
      have h (x : Config 3) : g.otherMirror.molecule.coulombEnergy x = g.molecule.coulombEnergy x := by
        have hp (y : R3) : g.otherMirror.molecule.potential y = g.molecule.potential y :=
          Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1) (fun i => 1 / dist y (g.position i))
        simp only [Molecule.coulombEnergy,hp]
      intro x
      rw [← h,g.otherMirror.reflect_coulomb,h])

def cycle : Motion g.molecule := (other g).comp ((mirror g).comp ((other g).comp (mirror g)))

open LocalizedGap

def s : Labels := Equiv.swap 1 2
def c : Labels := (Equiv.swap 0 2 * s)^2

theorem mirror_product (G : LocalizedGap) (hr : G.Radial) (π : Labels) (x : Config 3) :
    G.trial.product g (s * π : Labels) ((mirror g).act x) = G.trial.product g π x :=
  product_isometry g G hr g.reflect s g.reflect_dist g.reflect_position _ (fun _ _ => rfl) π x

theorem cycle_product (G : LocalizedGap) (hr : G.Radial) (π : Labels) (x : Config 3) :
    G.trial.product g (c * π : Labels) ((cycle g).act x) = G.trial.product g π x := by
  have hp : ∀ i, g.siteCycle (g.position i) = g.position (c i) := by
    intro i
    rw [g.siteCycle_position]
    congr 1
    fin_cases i <;> rfl
  exact product_isometry g G hr g.siteCycle c (by
    intro y z
    simp only [EquilateralTrimer.siteCycle,g.reflect_dist,g.otherMirror.reflect_dist])
      hp g.cycleConfig g.pos_cycleConfig π x

end Motion


namespace LocalizedGap

variable (G : LocalizedGap) (H : HeatResolvent g.molecule)

def overlapEquiv (hD : 384*G.R ≤ D) : G.block g H ≃ₗ[ℂ] (Labels → ℂ) := by
  have := G.block_finite g H hD
  have h : Module.finrank ℂ (G.block g H) = Module.finrank ℂ (Labels → ℂ) :=
    (G.block_count g H hD).trans (by simp [Labels,Fintype.card_perm,Nat.factorial])
  exact LinearEquiv.ofBijective _ ⟨G.overlap_injective g H hD,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (G.overlap_injective g H hD)⟩

def action (S : Motion g.molecule) : G.block g H →ₗ[ℂ] G.block g H :=
  (S.pull.toLinearMap.comp (G.block g H).subtype).codRestrict _
    (fun x => S.preserves H _ x.property)

def inverseBlock := H.B.toLinearMap.restrict (G.block_invariant g H)

lemma action_commutes (S : Motion g.molecule) (x : G.block g H) :
    G.inverseBlock g H (G.action g H S x) = G.action g H S (G.inverseBlock g H x) :=
  Subtype.ext (S.commutes H x)

lemma overlap_action (hD : 384*G.R ≤ D) (S : Motion g.molecule) (p q : Labels)
    (h : ∀ x, G.trial.product g q (S.act x) = G.trial.product g p x)
    (x : G.block g H) :
    G.overlapEquiv g H hD (G.action g H S x) p = G.overlapEquiv g H hD x q := by
  have hw : S.pull (G.trialWave g q) = G.trialWave g p := by
    apply Lp.ext
    refine (S.pull_ae _).trans ?_
    filter_upwards [S.mp.quasiMeasurePreserving.ae (G.trialWave_ae g q),G.trialWave_ae g p]
      with y hy hz
    exact hy.trans ((h y).trans hz.symm)
  change ⟪G.trialWave g p,H.B (S.pull x)⟫_ℂ = ⟪G.trialWave g q,H.B x⟫_ℂ
  rw [← hw,S.commutes,S.pull.inner_map_map]

end LocalizedGap

end MolecularGround.Fractional.Trimer
