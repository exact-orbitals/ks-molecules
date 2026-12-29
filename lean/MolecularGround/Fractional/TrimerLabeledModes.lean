module

public import MolecularGround.Fractional.TrimerCharacters

/-! Physical permutation labels of the six scalar modes. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

open Central EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)
    (hD : 384*G.R ≤ D)

include hD in
lemma pull_scalar (S : Motion g.molecule) (p : Labels → Labels)
    (hp : ∀ i y, G.trial.product g (p i) (S.act y) = G.trial.product g i y)
    (x : G.block g H) (a : ℂ)
    (h : ∀ i, G.overlapEquiv g H hD x (p i) = a * G.overlapEquiv g H hD x i) :
    S.pull x = a • (x : HeatSpace) := by
  have h' : G.action g H S x = a • x := by
    apply (G.overlapEquiv g H hD).injective
    rw [map_smul]
    funext i
    exact (G.overlap_action g H hD S i (p i) (hp i) x).trans (h i)
  exact congrArg Subtype.val h'

include hD in
lemma cycle_sum (hr : G.Radial) (x : G.block g H)
    (h : averages (G.overlapEquiv g H hD x) = 0) :
    (x : HeatSpace) + (Motion.cycle g).pull x +
      (Motion.cycle g).pull ((Motion.cycle g).pull x) = 0 := by
  let S := Motion.cycle g
  let A := G.action g H S
  have he (v) (i) := G.overlap_action g H hD S i (Motion.c*i) (Motion.cycle_product g G hr i) v
  have h' : x + A x + A (A x) = 0 := by
    apply (G.overlapEquiv g H hD).injective
    funext i
    simp only [map_zero,map_add,Pi.add_apply,Pi.zero_apply,A]
    simp only [he]; simpa only [orbitSum,mul_assoc] using orbit_zero h i
  exact congrArg Subtype.val h'

structure BlockLabels where
  t : G.block g H
  a : G.block g H
  o : G.block g H
  v : Fin 4 → G.block g H
  tn : ‖t‖ = 1
  an : ‖a‖ = 1
  onorm : ‖o‖ = 1
  vs : Orthonormal ℂ v
  te : H.B t = trivialValue (G.matrix g H hD) • (t : HeatSpace)
  ae : H.B a = signValue (G.matrix g H hD) • (a : HeatSpace)
  oe : H.B o = standardValue (G.matrix g H hD) • (o : HeatSpace)
  ve : ∀ i, H.B (v i) = standardValue (G.matrix g H hD) • (v i : HeatSpace)
  tp : ∀ σ, (Motion.electrons g.molecule σ).pull t = t
  ap : ∀ σ, (Motion.electrons g.molecule σ).pull a = parity σ • (a : HeatSpace)
  op : (Motion.electrons g.molecule Central.swap).pull o = -(o : HeatSpace)
  tc : (Motion.cycle g).pull t = t
  ac : (Motion.cycle g).pull a = a
  tm : (Motion.mirror g).pull t = t
  am : (Motion.mirror g).pull a = -(a : HeatSpace)
  vc : ∀ i, (v i : HeatSpace) + (Motion.cycle g).pull (v i) +
    (Motion.cycle g).pull ((Motion.cycle g).pull (v i)) = 0

set_option maxHeartbeats 900000 in
lemma block_labels (hr : G.Radial) : Nonempty (G.BlockLabels g H hD) := by
  have hc := G.matrix_central g H hD hr
  obtain ⟨t,tn,te,b,bt⟩ := G.unit_line g H hD 1 one_ne_zero _ (trivial_eigen _ hc)
  obtain ⟨a,an,ae,d,da⟩ := G.unit_line g H hD parity
    (fun h => by have hh := congrFun h 1; simp at hh) _ (sign_eigen _ hc)
  obtain ⟨o,onorm,oe,f,fo⟩ := G.unit_line g H hD odd
    (fun h => by have hh := congrFun h 1; simp [odd_one] at hh) _ (standard_eigen _ hc odd_average)
  obtain ⟨v,vs,hv⟩ := G.four_standard g H hD hr
  refine ⟨⟨t,a,o,v,tn,an,onorm,vs,te,ae,oe,fun i => (hv i).2,?_,?_,?_,?_,?_,?_,?_,
    fun i => G.cycle_sum g H hD hr _ (hv i).1⟩⟩
  · intro σ
    rw [G.pull_scalar g H hD (Motion.electrons g.molecule σ) (· * σ) (product_permute g G σ) t 1,one_smul]
    simp [bt]
  · intro σ
    apply G.pull_scalar g H hD (Motion.electrons g.molecule σ) (· * σ) (product_permute g G σ)
    simp [da,mul_left_comm,mul_comm]
  · rw [G.pull_scalar g H hD (Motion.electrons g.molecule Central.swap) (· * Central.swap) (product_permute g G Central.swap) o (-1),
      neg_one_smul]
    intro i
    have hx : odd (i * Central.swap) = -odd i := congrFun odd_sign i
    simp [fo,hx]
  · rw [G.pull_scalar g H hD (Motion.cycle g) (Motion.c * ·) (Motion.cycle_product g G hr) t 1,one_smul]
    simp [bt]
  · rw [G.pull_scalar g H hD (Motion.cycle g) (Motion.c * ·) (Motion.cycle_product g G hr) a 1,one_smul]
    simp [da]
  · rw [G.pull_scalar g H hD (Motion.mirror g) (Motion.s * ·) (Motion.mirror_product g G hr) t 1,one_smul]
    simp [bt]
  · rw [G.pull_scalar g H hD (Motion.mirror g) (Motion.s * ·) (Motion.mirror_product g G hr) a (-1),neg_one_smul]
    simp [da]

private lemma cycle_orth (S : Motion g.molecule) (x y : HeatSpace)
    (hx : S.pull x = x) (hy : y + S.pull y + S.pull (S.pull y) = 0) : ⟪x,y⟫_ℂ = 0 := by
  have hi (z : HeatSpace) : ⟪x,S.pull z⟫_ℂ = ⟪x,z⟫_ℂ := by
    simpa only [hx] using S.pull.inner_map_map x z
  have he := congrArg (fun w => ⟪x,w⟫_ℂ) hy
  simp only [inner_add_right,inner_zero_right,hi] at he
  linear_combination he / 3

namespace BlockLabels

variable {g G H hD} (P : G.BlockLabels g H hD)

def vector : Six → G.block g H
  | none => P.a
  | some none => P.t
  | some (some i) => P.v i

lemma ortho : Orthonormal ℂ P.vector := by
  have ha : ⟪P.t,P.a⟫_ℂ = 0 := by
    have he := (Motion.mirror g).pull.inner_map_map (P.t : HeatSpace) (P.a : HeatSpace)
    rw [P.tm,P.am,inner_neg_right] at he
    change ⟪(P.t : HeatSpace),(P.a : HeatSpace)⟫_ℂ = 0
    linear_combination -he / 2
  have ht (i) : ⟪P.t,P.v i⟫_ℂ = 0 := cycle_orth g _ _ _ P.tc (P.vc i)
  have hs (i) : ⟪P.a,P.v i⟫_ℂ = 0 := cycle_orth g _ _ _ P.ac (P.vc i)
  constructor
  · rintro (_|(_|i))
    · exact P.an
    · exact P.tn
    · exact P.vs.1 i
  · rintro (_|(_|i)) (_|(_|j)) h
    · exact False.elim (h rfl)
    · rw [← inner_conj_symm]; simp [vector,ha]
    · exact hs j
    · exact ha
    · exact False.elim (h rfl)
    · exact ht j
    · rw [← inner_conj_symm]; simp [vector,hs]
    · rw [← inner_conj_symm]; simp [vector,ht]
    · exact P.vs.2 (show i ≠ j from fun h' => h (by rw [h']))

end BlockLabels

lemma real_eigen (v : G.block g H) (hv : ‖v‖ = 1) (r : ℂ)
    (he : H.B v = r • (v : HeatSpace)) :
    H.B v = (r.re : ℂ) • (v : HeatSpace) := by
  have h := H.positive.isSymmetric (v : HeatSpace) (v : HeatSpace)
  change ⟪H.B v,(v : HeatSpace)⟫_ℂ = ⟪(v : HeatSpace),H.B v⟫_ℂ at h
  rw [he,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
    show ‖(v : HeatSpace)‖ = 1 from hv] at h
  have hi := congrArg Complex.im h
  simp at hi
  have hr : r = (r.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  exact he.trans (congrArg (· • (v : HeatSpace)) hr)

def root : Six → ℂ
  | none => signValue (G.matrix g H hD)
  | some none => trivialValue (G.matrix g H hD)
  | some (some _) => standardValue (G.matrix g H hD)

def energy (i : Six) : ℝ := (G.root g H hD i).re⁻¹ - H.c

namespace BlockLabels

variable {g G H hD} (P : G.BlockLabels g H hD)

lemma eig (i : Six) : H.B (P.vector i) = G.root g H hD i • (P.vector i : HeatSpace) := by
  rcases i with _|(_|i)
  · exact P.ae
  · exact P.te
  · exact P.ve i

lemma modes : ∃ Q : LowModes g.molecule G.level Six,
    Q.u = (fun i x => (P.vector i : HeatSpace) x) ∧ Q.A = G.energy g H hD := by
  have he i := G.eigenmode g H (P.vector i) (P.ortho.1 i) _
    (G.real_eigen g H _ (P.ortho.1 i) _ (P.eig i))
  choose du l h using (fun i => (he i).2)
  have hi (i j : Six) :
      (∫ x, ⟪(P.vector i : HeatSpace) x,(P.vector j : HeatSpace) x⟫_ℂ) =
        if i = j then 1 else 0 := by
    rw [← L2.inner_def]
    exact orthonormal_iff_ite.mp P.ortho i j
  exact ⟨⟨fun i => (P.vector i : HeatSpace),du,l,G.energy g H hD,fun i => (h i).1,
    fun i => (h i).2,fun i => (hi i i).trans (ite_eq_left rfl),
    fun i j hij => (hi i j).trans (ite_eq_right hij),fun i => (he i).1⟩,rfl,rfl⟩
set_option maxRecDepth 4096

include P in
lemma cyclic (i : Fin 4) : ∀ᵐ x, (P.v i : HeatSpace) x + (P.v i : HeatSpace) (g.cycleConfig x) +
    (P.v i : HeatSpace) (g.cycleConfig (g.cycleConfig x)) = 0 := by
  let V : HeatSpace := P.v i
  let S := Motion.cycle g
  have hz := Lp.coeFn_add (V + S.pull V) (S.pull (S.pull V))
  have hc : V + S.pull V + S.pull (S.pull V) = 0 := P.vc i
  rw [hc] at hz
  filter_upwards [hz,Lp.coeFn_add V (S.pull V), S.pull_ae V, S.pull_ae (S.pull V),
    S.mp.quasiMeasurePreserving.ae (S.pull_ae V),
    Lp.coeFn_zero ℂ 2 (volume : Measure (Config 3))] with x hx ha hb hd he hf
  change (0 : HeatSpace) x = (V + S.pull V) x + S.pull (S.pull V) x at hx
  change (V + S.pull V) x = V x + S.pull V x at ha
  change S.pull V x = V (S.act x) at hb
  change S.pull (S.pull V) x = S.pull V (S.act x) at hd
  change S.pull V (S.act x) = V (S.act (S.act x)) at he
  rw [ha,hb,hd,he,hf] at hx
  exact hx.symm

include P in
lemma floor : Nonempty (g.SpatialFloor (G.energy g H hD none)) := by
  obtain ⟨Q,hu,ha⟩ := P.modes
  rw [← ha]
  refine ⟨G.spatialFloor g hD Q ?_ ?_⟩
  · rw [hu]
    intro π
    have h := (Motion.electrons g.molecule π).pull_ae P.t
    rw [P.tp] at h
    exact h.symm
  · rw [hu]
    exact P.cyclic

include P in
lemma odd_trial : ∃ (u : Config 3 → ℂ) (du : Fin 3 × Fin 3 → Config 3 → ℂ),
    HasH1Gradient u du ∧ (∀ᵐ x, u (permute (Equiv.swap 0 1) x) = -u x) ∧
      (∫ x, ‖u x‖^2) = 1 ∧ energyForm g.molecule u du = G.energy g H hD (some (some 0)) := by
  let V : HeatSpace := P.o
  let r := (standardValue (G.matrix g H hD)).re⁻¹
  have hn : ‖V‖ = 1 := P.onorm
  obtain ⟨du,l,hu,hl⟩ := (G.eigenmode g H P.o P.onorm _
    (G.real_eigen g H _ P.onorm _ P.oe)).2
  refine ⟨V,du,hu.hasH1Gradient,?_,?_,?_⟩
  · have h := (Motion.electrons g.molecule Central.swap).pull_ae P.o
    rw [P.op] at h
    exact h.symm.trans (Lp.coeFn_neg V)
  · have h : ‖V‖^2 = ∫ x, ‖V x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae
        (Filter.EventuallyEq.rfl : V =ᵐ[volume] ⇑V) (Filter.EventuallyEq.rfl : V =ᵐ[volume] ⇑V)]
      simp only [real_inner_self_eq_norm_sq]
    rw [← h,hn,one_pow]
  · have he : (r : ℂ) • V =ᵐ[volume] g.molecule.shifted (-H.c) V l := by
      rw [show (r : ℂ) • V = r • V from (RCLike.real_smul_eq_coe_smul (K := ℂ) r V).symm]
      filter_upwards [Lp.coeFn_smul r V,hl] with x hx hy
      change g.molecule.shifted (r-H.c) V l x = 0 at hy
      unfold Molecule.shifted at hy ⊢
      rw [show g.molecule.coulombEnergy x - (r - H.c) =
        (g.molecule.coulombEnergy x - -H.c) - r by ring,sub_smul,← add_sub_assoc] at hy
      exact hx.trans (sub_eq_zero.mp hy).symm
    have hi := H.form_identity (U := V) .rfl hu he
    rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hn] at hi
    simp at hi
    change energyForm g.molecule V du = r - H.c
    linarith

end BlockLabels

theorem neutral_of_labels (hr : G.Radial)
    (h : ExchangeComparison (G.energy g H hD none - G.energy g H hD (some none))
      (G.energy g H hD (some (some 0)) - G.energy g H hD (some none))) :
    Nonempty g.NeutralExchange := by
  obtain ⟨P⟩ := G.block_labels g H hD hr
  obtain ⟨F⟩ := P.floor
  obtain ⟨u,du,hu,ho,hn,he⟩ := P.odd_trial
  refine g.neutralExchange_of_spatial (E := G.energy g H hD (some none)) h ?_ hu ho (by rw [hn]; exact zero_lt_one) ?_
  · rw [show G.energy g H hD (some none) + (G.energy g H hD none - G.energy g H hD (some none)) = G.energy g H hD none by ring]
    exact F
  · rw [he,hn,mul_one,add_sub_cancel]

end MolecularGround.Fractional.Trimer.LocalizedGap
