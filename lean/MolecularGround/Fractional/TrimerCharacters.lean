module

public import MolecularGround.Fractional.TrimerCentralBlock

/-! The trivial, sign and site-standard spaces of the exact six-product matrix. -/

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Motion LocalizedGap

namespace Central

def parity (p : Labels) : ℂ := ((Equiv.Perm.sign p : ℤ) : ℂ)

@[simp] lemma parity_mul (p q : Labels) : parity (p*q) = parity p * parity q := by
  simp [parity]

@[simp] lemma parity_one : parity 1 = 1 := by simp [parity]

@[simp] lemma parity_s : parity s = -1 := by
  simp [parity,s,Equiv.Perm.sign_swap (by decide : (1:Fin 3) ≠ 2)]

@[simp] lemma parity_c : parity c = 1 := by
  rw [c,sq,parity_mul,parity_mul,parity_s]
  simp [parity,Equiv.Perm.sign_swap (by decide : (0:Fin 3) ≠ 2)]

variable (A : Coeff →ₗ[ℂ] Coeff)

def trivialValue := entry A 1 + 2 * entry A c + 3 * entry A s
def signValue := entry A 1 + 2 * entry A c - 3 * entry A s
def standardValue := entry A 1 - entry A c

lemma trivial_eigen (h : Central A) : A 1 = trivialValue A • (1 : Coeff) := by
  funext p
  rw [formula A h]
  simp [orbitSum,trivialValue]; ring

lemma sign_eigen (h : Central A) : A parity = signValue A • parity := by
  funext p
  rw [formula A h]
  simp [orbitSum,signValue]; ring

def averages : Coeff →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (orbitSum v 1,orbitSum v s)
  map_add' x y := by ext <;> simp [orbitSum] <;> ring
  map_smul' x y := by ext <;> simp [orbitSum] <;> ring

lemma cycle_third : c*c*c = 1 := by decide +kernel

lemma orbit_rotate (v : Coeff) (p : Labels) : orbitSum v (c*p) = orbitSum v p := by
  unfold orbitSum
  rw [← mul_assoc,← mul_assoc,cycle_third,one_mul]
  ring

set_option maxHeartbeats 800000 in
lemma orbit_zero {v : Coeff} (hv : averages v = 0) (p : Labels) : orbitSum v p = 0 := by
  have h1 : orbitSum v 1 = 0 := congrArg Prod.fst hv
  have h2 : orbitSum v s = 0 := congrArg Prod.snd hv
  have h3 : orbitSum v c = 0 := by simpa using (orbit_rotate v 1).trans h1
  have h4 : ∀ q : Labels, q = 1 ∨ q = c ∨ q = c*c ∨ q = s ∨ q = c*s ∨ q = c*c*s := by
    decide +kernel
  rcases h4 p with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact h3
  · exact (orbit_rotate v c).trans h3
  · exact h2
  · exact (orbit_rotate v s).trans h2
  rw [mul_assoc,orbit_rotate,orbit_rotate,h2]

lemma standard_eigen (h : Central A) {v : Coeff} (hv : averages v = 0) :
    A v = standardValue A • v := by
  funext p
  rw [formula A h,orbit_zero hv,orbit_zero hv]
  simp [standardValue]

def swap : Labels := Equiv.swap 0 1

def odd : Coeff := fun p => (if p = 1 then 1 else 0) - (if p = c then 1 else 0) -
  ((if p * swap = 1 then 1 else 0) - (if p * swap = c then 1 else 0))

lemma odd_sign : right swap odd = -odd := by
  funext p
  have hs : swap*swap = 1 := by decide +kernel
  simp only [right,odd,mul_assoc,hs,mul_one,Pi.neg_apply]
  ring

lemma odd_one : odd 1 = 1 := by
  simp [odd,show (1:Labels) ≠ c by decide +kernel, show swap ≠ 1 by decide +kernel,
    show swap ≠ c by decide +kernel]

lemma odd_average : averages odd = 0 := by
  let d (p : Labels) : ℂ := if p = 1 then 1 else 0
  have he (p : Labels) : odd p = d p - d (c*c*p) - (d (p*swap) - d (c*c*(p*swap))) := by
    have h (p : Labels) : c*c*p = 1 ↔ p = c := by rw [← cycle_third]; simp
    simp only [odd,d,h]
  have hz (p : Labels) : orbitSum odd p = 0 := by
    unfold orbitSum
    simp only [he,← mul_assoc,cycle_third,one_mul]
    ring
  exact Prod.ext (hz 1) (hz s)

end Central

namespace LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)
    (hD : 384*G.R ≤ D)

open Central

include hD

lemma block_eigen (v : G.block g H) (r : ℂ)
    (he : G.matrix g H hD (G.overlapEquiv g H hD v) = r • G.overlapEquiv g H hD v) :
    H.B v = r • (v : HeatSpace) := by
  have h : G.inverseBlock g H v = r • v := by
    apply (G.overlapEquiv g H hD).injective
    rw [← G.matrix_apply g H hD,map_smul]
    exact he
  exact congrArg Subtype.val h

lemma unit_line (v : Coeff) (hv : v ≠ 0) (r : ℂ) (he : G.matrix g H hD v = r • v) :
    ∃ x : G.block g H, ‖x‖ = 1 ∧ H.B x = r • (x : HeatSpace) ∧
      ∃ a : ℂ, G.overlapEquiv g H hD x = a • v := by
  let e := G.overlapEquiv g H hD
  let y := e.symm v
  have hy : y ≠ 0 := by
    intro h
    exact hv ((e.apply_symm_apply v).symm.trans (by change e y = 0; rw [h,map_zero]))
  let a : ℂ := ↑(‖y‖⁻¹)
  have hm : G.overlapEquiv g H hD (a • y) = a • v :=
    (e.map_smul a y).trans (congrArg (a • ·) (e.apply_symm_apply v))
  refine ⟨a • y, ?_, G.block_eigen g H hD _ _ ?_,a,hm⟩
  · rw [norm_smul,show ‖a‖ = ‖y‖⁻¹ by simp [a],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · rw [hm,map_smul,he,smul_comm]

lemma four_standard (hr : G.Radial) :
    ∃ v : Fin 4 → G.block g H, Orthonormal ℂ v ∧ ∀ i,
      averages (G.overlapEquiv g H hD (v i)) = 0 ∧
      H.B (v i) = standardValue (G.matrix g H hD) • (v i : HeatSpace) := by
  have := G.block_finite g H hD
  let e := G.overlapEquiv g H hD
  let F := averages.comp e.toLinearMap
  have h : 4 ≤ Module.finrank ℂ (LinearMap.ker F) := by
    have hi := F.finrank_range_add_finrank_ker
    rw [G.block_count g H hD] at hi
    have hh := (LinearMap.range F).finrank_le
    simp at hh
    omega
  let V := LinearMap.ker F
  let b := stdOrthonormalBasis ℂ V
  let v : Fin 4 → G.block g H := fun i => b (Fin.castLE h i)
  have hv : Orthonormal ℂ v :=
    (b.orthonormal.comp (Fin.castLE h) (Fin.castLE_injective h)).comp_linearIsometry V.subtypeₗᵢ
  refine ⟨v,hv,fun i => ?_⟩
  have hz : averages (e (v i)) = 0 := (b (Fin.castLE h i)).property
  exact ⟨hz,G.block_eigen g H hD _ _ (standard_eigen _ (G.matrix_central g H hD hr) hz)⟩

end LocalizedGap

end MolecularGround.Fractional.Trimer
