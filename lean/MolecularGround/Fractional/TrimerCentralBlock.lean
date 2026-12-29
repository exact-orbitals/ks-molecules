module

public import MolecularGround.Fractional.TrimerBlockMotions

/-! The resolvent in localized coordinates is central convolution on S₃. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Motion LocalizedGap

abbrev Coeff := Labels → ℂ

def right (p : Labels) (v : Coeff) : Coeff := fun q => v (q * p)
def left (p : Labels) (v : Coeff) : Coeff := fun q => v (p * q)

structure Central (A : Coeff →ₗ[ℂ] Coeff) : Prop where
  electron : ∀ p v, A (right p v) = right p (A v)
  mirror : ∀ v, A (left s v) = left s (A v)
  cycle : ∀ v, A (left c v) = left c (A v)

namespace Central

variable (A : Coeff →ₗ[ℂ] Coeff)

def entry (p : Labels) := A (Pi.single p 1) 1

private lemma class_function (h : Central A) (r : Labels)
    (hl : ∀ v, A (left r v) = left r (A v)) (p : Labels) :
    entry A (r*p*r⁻¹) = entry A p := by
  have he : left r (right r⁻¹ (Pi.single (r*p*r⁻¹) 1)) = Pi.single p 1 := by
    funext q
    simp [left,right,Pi.single_apply]
  unfold entry
  conv_rhs => rw [← he,hl,h.electron]
  simp [left,right]

set_option maxHeartbeats 1200000 in
lemma sum_six (f : Coeff) :
    (∑ i, f i) = f 1 + f c + f (c*c) + f s + f (c*s) + f (c*c*s) := by
  have he : (Finset.univ : Finset Labels) = {1,c,c*c,s,c*s,c*c*s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    decide +kernel
  rw [he]
  simp only [Finset.sum_insert (show (1 : Labels) ∉ ({c,c*c,s,c*s,c*c*s} : Finset Labels) by decide +kernel),
    Finset.sum_insert (show c ∉ ({c*c,s,c*s,c*c*s} : Finset Labels) by decide +kernel),
    Finset.sum_insert (show c*c ∉ ({s,c*s,c*c*s} : Finset Labels) by decide +kernel),
    Finset.sum_insert (show s ∉ ({c*s,c*c*s} : Finset Labels) by decide +kernel),
    Finset.sum_insert (show c*s ∉ ({c*c*s} : Finset Labels) by decide +kernel),Finset.sum_singleton]
  ring

def orbitSum (v : Coeff) (p : Labels) := v p + v (c*p) + v (c*c*p)

lemma formula (h : Central A) (v : Coeff) (p : Labels) :
    A v p = (entry A 1 - entry A c) * v p +
      entry A c * orbitSum v p + entry A s * orbitSum v (s*p) := by
  have h1 := class_function A h s h.mirror c
  have h2 := class_function A h c h.cycle s
  have h3 := class_function A h c h.cycle (c*c*s)
  rw [show s*c*s⁻¹ = c*c by decide +kernel] at h1
  rw [show c*s*c⁻¹ = c*c*s by decide +kernel] at h2
  rw [show c*(c*c*s)*c⁻¹ = c*s by decide +kernel,h2] at h3
  have he (w : Coeff) : A w 1 = ∑ i, w i * entry A i := by
    have hsum : (∑ i, w i • (Pi.single i 1 : Coeff)) = w := by
      ext i : 1
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← hsum,map_sum,Finset.sum_apply]
    simp [entry]
  have hyp := he (right p v)
  rw [h.electron,sum_six] at hyp
  simp only [right,one_mul,h1,h2,h3] at hyp
  unfold orbitSum
  simp only [mul_assoc] at hyp ⊢
  linear_combination hyp

end Central

namespace LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)
    (hD : 384*G.R ≤ D)

def matrix (hD : 384*G.R ≤ D) : Coeff →ₗ[ℂ] Coeff :=
  let e := G.overlapEquiv g H hD
  e.toLinearMap.comp ((G.inverseBlock g H).comp e.symm.toLinearMap)

include hD

lemma matrix_apply (x : G.block g H) :
    G.matrix g H hD (G.overlapEquiv g H hD x) = G.overlapEquiv g H hD (G.inverseBlock g H x) := by
  simp [matrix]

private lemma matrix_motion (S : Motion g.molecule) (p : Labels → Labels)
    (hp : ∀ π x, G.trial.product g (p π) (S.act x) = G.trial.product g π x) (v : Coeff) :
    G.matrix g H hD (fun i => v (p i)) = fun i => G.matrix g H hD v (p i) := by
  obtain ⟨x,rfl⟩ := (G.overlapEquiv g H hD).surjective v
  have hh (y : G.block g H) : (fun i => G.overlapEquiv g H hD y (p i)) =
      G.overlapEquiv g H hD (G.action g H S y) :=
    funext fun i => (G.overlap_action g H hD S i (p i) (hp i) y).symm
  refine (congrArg (G.matrix g H hD) (hh x)).trans ((G.matrix_apply g H hD _).trans ?_)
  refine (congrArg (G.overlapEquiv g H hD) (G.action_commutes g H S x)).trans ?_
  refine (hh (G.inverseBlock g H x)).symm.trans ?_
  exact congrArg (fun w : Coeff => fun i => w (p i)) (G.matrix_apply g H hD x).symm

theorem matrix_central (hr : G.Radial) : Central (G.matrix g H hD) where
  electron p v := G.matrix_motion g H hD (Motion.electrons g.molecule p)
    (fun i => i*p) (product_permute g G p) v
  mirror v := G.matrix_motion g H hD (Motion.mirror g) (fun i => s*i)
    (Motion.mirror_product g G hr) v
  cycle v := G.matrix_motion g H hD (Motion.cycle g) (fun i => c*i)
    (Motion.cycle_product g G hr) v

end LocalizedGap

end MolecularGround.Fractional.Trimer
