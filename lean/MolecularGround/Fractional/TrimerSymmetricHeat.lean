module

public import MolecularGround.Fractional.TrimerHeatCompression
public import MolecularGround.Fractional.TrimerLabeledModes

/-! The heat operator shifted at the trivial level contracts the electron-symmetric subspace. -/

open MeasureTheory
open scoped InnerProductSpace CStarAlgebra ComplexOrder

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open LowSpectrum

def SymmetricWave (mol : Molecule) (v : HeatSpace) :=
  ∀ p, (Motion.electrons mol p).pull v = v

namespace LocalizedGap

variable {D : ℝ} {g : EquilateralTrimer D} {G : LocalizedGap} {H : HeatResolvent g.molecule}
  {hD : 384*G.R ≤ D}

lemma symmetric_positive {v : HeatSpace} (hv : SymmetricWave g.molecule v) (a : ℝ) :
    SymmetricWave g.molecule (positivePart H.B a v) := by
  intro p
  let S := Motion.electrons g.molecule p
  have h : Commute H.B S.pull.toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun w => S.commutes H w)
  have he : positivePart H.B a (S.pull v) = S.pull (positivePart H.B a v) :=
    DFunLike.congr_fun (HeatResolvent.positive_commute H.B _ a h).eq v
  exact he.symm.trans (congrArg _ (hv p))

namespace BlockLabels

variable (P : G.BlockLabels g H hD)

set_option maxHeartbeats 600000 in
lemma symmetric_line (x : G.block g H) (hx : SymmetricWave g.molecule x) :
    ∃ a : ℂ, (x : HeatSpace) = a • (P.t : HeatSpace) := by
  let e := G.overlapEquiv g H hD
  have hc (y : G.block g H) (hy : SymmetricWave g.molecule y) (p : Labels) : e y 1 = e y p := by
    have he := G.overlap_action g H hD (Motion.electrons g.molecule p) 1 (1*p)
      (product_permute g G p 1) y
    rw [show G.action g H (Motion.electrons g.molecule p) y = y from Subtype.ext (hy p),one_mul] at he
    exact he
  have ht : e P.t 1 ≠ 0 := by
    intro h
    have h0 : P.t = 0 := e.injective (by
      rw [map_zero]
      funext p
      exact (hc _ P.tp p).symm.trans h)
    have hn := P.tn
    rw [h0,norm_zero] at hn
    exact zero_ne_one hn
  let a := e x 1 / e P.t 1
  have he : x = a • P.t := by
    apply e.injective
    rw [map_smul]
    funext p
    rw [Pi.smul_apply,smul_eq_mul,← hc _ P.tp p,← hc _ hx p]
    exact (div_mul_cancel₀ _ ht).symm
  exact ⟨a,congrArg Subtype.val he⟩

private lemma pos_symm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (B : X →L[ℂ] X) (a : ℝ) (x y : X) : ⟪positivePart B a x,y⟫_ℂ = ⟪x,positivePart B a y⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg (polynomial B a))).isSymmetric _ _

lemma symmetric_kernel {v : HeatSpace} (hv : SymmetricWave g.molecule v)
    (ho : ⟪(P.t : HeatSpace),v⟫_ℂ = 0) :
    positivePart H.B (H.c+G.level) v = 0 := by
  let A := positivePart H.B (H.c+G.level)
  have hs : ⟪A (A v),v⟫_ℂ = ⟪A v,A v⟫_ℂ := pos_symm H.B _ _ _
  obtain ⟨a,ha⟩ := P.symmetric_line ⟨A (A v),A v,rfl⟩
    (symmetric_positive (H := H) (symmetric_positive (H := H) hv _) _)
  change A (A v) = _ at ha
  rw [ha,inner_smul_left,ho,mul_zero,eq_comm,inner_self_eq_zero] at hs
  exact hs

lemma heat_label (i : EquilateralTrimer.Six) (E : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    H.evolution E t (P.vector i) =
      Real.exp (-(t*(G.energy g H hD i-E))) • (P.vector i : HeatSpace) := by
  have he := G.real_eigen g H _ (P.ortho.1 i) _ (P.eig i)
  refine H.evolution_eigen E _ _ ?_ he ht
  intro h
  rw [h,Complex.ofReal_zero,zero_smul] at he
  have hz : (P.vector i : HeatSpace) = 0 := H.injective (he.trans (map_zero _).symm)
  have hn : ‖(P.vector i : HeatSpace)‖ = 1 := P.ortho.1 i
  rw [hz,norm_zero] at hn
  exact zero_ne_one hn

include P in
lemma symmetric_contract {v : HeatSpace} (hv : SymmetricWave g.molecule v)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖H.evolution (G.energy g H hD (some none)) t v‖ ≤ ‖v‖ := by
  let T : HeatSpace := P.t
  let E := G.energy g H hD (some none)
  let U := H.evolution E t
  let a := ⟪T,v⟫_ℂ
  let w := v - a • T
  have hw : SymmetricWave g.molecule w := by
    intro p
    unfold w T
    rw [map_sub,map_smul,P.tp,hv]
  have ho : ⟪T,w⟫_ℂ = 0 := by
    unfold w
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,show ‖T‖ = 1 from P.tn]
    simp [a]
  have hk := P.symmetric_kernel hw ho
  have hl : E < G.level :=
    (G.eigenmode g H P.t P.tn _ (G.real_eigen g H _ P.tn _ P.te)).1
  have hle : ‖U w‖ ≤ ‖w‖ := (H.evolution_decay E w G.level hk ht).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht (sub_nonneg.mpr hl.le)))))
  have hu : ⟪T,U w⟫_ℂ = 0 := by
    obtain ⟨x,hx⟩ := P.t.property
    let A := positivePart H.B (H.c+G.level)
    change A x = T at hx
    have he : ⟪A x,U w⟫_ℂ = ⟪x,A (U w)⟫_ℂ := pos_symm H.B _ _ _
    rw [hx,show A (U w) = 0 from H.evolution_kernel E w _ hk t,inner_zero_right] at he
    exact he
  have ht' : U T = T := by
    simpa only [U,T,E,vector,sub_self,mul_zero,neg_zero,Real.exp_zero,one_smul] using
      P.heat_label (some none) (G.energy g H hD (some none)) ht
  have hsum : U (a • T + w) = a • T + U w := by
    calc
      _ = a • U T + U w := by
        unfold U HeatResolvent.evolution
        rw [map_add,map_smul,smul_add,smul_comm]
      _ = _ := by rw [ht']
  change ‖U v‖ ≤ ‖v‖
  rw [show v = a • T + w from by unfold w; abel]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hsum,norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ) (a • T) w,inner_smul_left,inner_smul_left,hu,ho]
  gcongr

end BlockLabels
end LocalizedGap
end MolecularGround.Fractional.Trimer
