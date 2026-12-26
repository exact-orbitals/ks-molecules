module
public import MolecularGround.Analysis.LeadingCoefficient
public import MolecularGround.Analysis.MinimalSpanWitness
open MeasureTheory
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace LogCoefficient

variable {m q : ℕ}

/-- The coefficient vectors corresponding to evaluations on the cone. -/
def factorSpace (F : LogCoefficient m q) (C : Set (Config m)) :
    Submodule ℂ (Fin F.size  →  ℂ) :=
  Submodule.span ℂ {a | ∃ l X, X∈C ∧ a=F.factor l X}

/-- Choose a finite generating evaluation family and a linear coordinate map
which represents all vectors of the finite-dimensional evaluation space. -/
theorem exists_linear_factor_coordinates (F : LogCoefficient m q) (C : Set (Config m)) :
    ∃ (N : ℕ) (l : Fin N → ℝ) (X : Fin N → Config m)
      (coord : (Fin F.size → ℂ)  →ₗ[ℂ] (Fin N → ℂ)),
      (∀ j, X j∈C) ∧
      (∀ a∈F.factorSpace C, a = ∑ j, coord a j • F.factor (l j) (X j)) ∧
      ∀ j, coord (F.factor (l j) (X j)) = Pi.single j 1 := by
  classical
  let V := F.factorSpace C
  let S : Set (Fin F.size → ℂ) := {a | ∃ l X, X∈C ∧ a=F.factor l X}
  obtain ⟨T,hT,hspan,hmin⟩ := exists_minimal_span_subset S
  let N := Fintype.card T
  let e : Fin N ≃ T := (Fintype.equivFin T).symm
  have he (j : Fin N) : ∃ l X, X∈C ∧ (e j).val=F.factor l X :=
    hT (e j).property
  choose l X hX heq using he
  have hmem (j : Fin N) : F.factor (l j) (X j) ∈ V :=
    Submodule.subset_span ⟨l j,X j,hX j,rfl⟩
  let g : Fin N → V := fun j => ⟨F.factor (l j) (X j), hmem j⟩
  let A : (Fin N → ℂ)  →ₗ[ℂ] V :=
    ∑ j, (LinearMap.proj j : (Fin N → ℂ)  →ₗ[ℂ] ℂ).smulRight (g j)
  have hA (a : Fin N → ℂ) : A a = ∑ j, a j • g j := by
    simp only [A,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  have hsurj : Function.Surjective A := by
    intro v
    have hv : v.val ∈ Submodule.span ℂ (T:Set (Fin F.size → ℂ)) := by
      rw [hspan]
      exact v.property
    have hspan' : Submodule.span ℂ (T:Set (Fin F.size → ℂ)) =
        Submodule.span ℂ (Set.range (fun j : Fin N => (g j).val)) := by
      congr 1
      ext a
      constructor
      · intro ha
        obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
        exact ⟨j,by simpa [g,← heq] using congrArg Subtype.val hj⟩
      · rintro ⟨j,rfl⟩
        simpa [g,← heq] using (e j).property
    rw [hspan'] at hv
    -- Express the member of the span of the finite family by a coefficient vector.
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    refine ⟨a,Subtype.ext ?_⟩
    rw [hA,Submodule.coe_sum]
    exact ha
  have hAinj : Function.Injective A := by
    intro a b hab
    apply sub_eq_zero.mp
    let w := a-b
    have h0 : A w=0 := by simp [w,map_sub,hab]
    have hsum : ∑ j, w j • F.factor (l j) (X j)=0 := by
      rw [hA] at h0
      have h := congrArg Subtype.val h0
      rw [Submodule.coe_sum] at h
      exact h
    funext j
    by_contra hj
    change w j ≠ 0 at hj
    let U := T.erase ((e j).val)
    let K := Submodule.span ℂ (U:Set (Fin F.size→ℂ))
    have hrest : (∑ k∈Finset.univ.erase j, w k • F.factor (l k) (X k))∈K := by
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hkj := (Finset.mem_erase.1 hk).1
      rw [← heq k]
      exact Finset.mem_erase.2 ⟨fun h => hkj (e.injective (Subtype.ext h)),(e k).property⟩
    have hsplit : (∑ k∈Finset.univ.erase j, w k • F.factor (l k) (X k))+
        w j • F.factor (l j) (X j)=0 := by
      rw [Finset.sum_erase_add Finset.univ (fun k => w k • F.factor (l k) (X k)) (Finset.mem_univ j)]
      exact hsum
    have hjK : w j • F.factor (l j) (X j)∈K := by
      have heqj : w j • F.factor (l j) (X j) = -(∑ k∈Finset.univ.erase j, w k • F.factor (l k) (X k)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [add_comm]
        exact hsplit
      rw [heqj]
      exact K.neg_mem hrest
    have hjK' := K.smul_mem (w j)⁻¹ hjK
    rw [smul_smul,inv_mul_cancel₀ hj,one_smul] at hjK'
    have hjK'' : (e j).val∈K := (heq j).symm ▸ hjK'
    exact hmin (e j).val (e j).property hjK''
  obtain ⟨B,hB⟩ := LinearMap.exists_rightInverse_of_surjective A (LinearMap.range_eq_top.2 hsurj)
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective V.subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hp (v : V) : P v.val=v := by
    simpa only [LinearMap.comp_apply,LinearMap.id_apply,Submodule.subtype_apply] using LinearMap.congr_fun hP v
  have hb (v : V) : A (B v)=v := by
    simpa only [LinearMap.comp_apply,LinearMap.id_apply] using LinearMap.congr_fun hB v
  refine ⟨N,l,X,B.comp P,hX,fun a ha => ?_,fun j => ?_⟩
  · have hh : A (B (P a)) = ⟨a,ha⟩ := (hb _).trans (hp ⟨a,ha⟩)
    have H := congrArg Subtype.val hh
    rw [hA,Submodule.coe_sum] at H
    exact H.symm
  · change B (P (F.factor (l j) (X j))) = Pi.single j 1
    rw [show F.factor (l j) (X j)=(g j).val from rfl,hp]
    apply hAinj
    rw [hb,hA,Finset.sum_eq_single j]
    · simp
    · intro k hk hne
      simp [Pi.single_apply,hne,Ne.symm hne]
    · intro h
      exact False.elim (h (Finset.mem_univ j))

/-- Rebase every coefficient on evaluations of the original coefficient,
with smooth logarithmic coordinates. Unused basis elements are removed and no
new exponential rate or weak equation is assumed. -/
theorem IsRegular.exists_value_rebase {F : LogCoefficient m q} {C : Set (Config m)}
    (hF : F.IsRegular C) :
    ∃ G : LogCoefficient m q, G.IsRegular C ∧
      (∀ j, ∃ l X, X∈C ∧ G.space j=F.value l X ∧ G.factor l X=Pi.single j 1) ∧
      ∀ l X, X∈C  →  G.value l X=F.value l X := by
  obtain ⟨N,l,X,coord,hX,hcoord,hdelta⟩ := exists_linear_factor_coordinates F C
  let G : LogCoefficient m q :=
    { size:=N, logDegree:=F.logDegree,
      space:=fun j => F.value (l j) (X j),
      coeff:=fun j p Y => coord (fun k => F.coeff k p Y) j }
  have hcoef (j : Fin N) (p : Fin (F.logDegree+1)) :
    (fun Y => G.coeff j p Y) =
      fun Y => ∑ k : Fin F.size, F.coeff k p Y * coord (Pi.single k 1) j := by
    funext Y
    have he : (fun k => F.coeff k p Y) = ∑ k, F.coeff k p Y • Pi.single k (1:ℂ) := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    change coord (fun k => F.coeff k p Y) j = _
    rw [he,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hfac (a : ℝ) (Y : Config m) (j : Fin N) : G.factor a Y j=coord (F.factor a Y) j := by
    have he : F.factor a Y=∑ p : Fin (F.logDegree+1),
        (a^(p:ℕ):ℝ) • (fun k => F.coeff k p Y) := by
      funext k
      simp [factor,Finset.sum_apply]
    have he' : F.factor a Y=∑ p : Fin (F.logDegree+1),
        ((a^(p:ℕ):ℝ):ℂ) • (fun k => F.coeff k p Y) := by
      funext k
      simp [factor,Finset.sum_apply,Complex.real_smul]
    rw [he',map_sum]
    simp [G,factor,Finset.sum_apply,map_smul,Complex.real_smul]
  obtain ⟨w,hw,hwF⟩ := hF.isWeightedH2
  refine ⟨G,⟨?_,?_,⟨w,hw,fun j => (hwF (l j) (X j)).1⟩⟩,
    fun j => ⟨l j,X j,hX j,rfl,?_⟩,fun a Y hY => ?_⟩
  · intro j p
    change ContDiffOn ℝ ∞ (fun Y => G.coeff j p Y) C
    rw [hcoef j p]
    exact ContDiffOn.sum fun k _ => (hF.smooth k p).mul contDiffOn_const
  · intro j p t ht Y hY
    change coord (fun k => F.coeff k p (t•Y)) j = coord (fun k => F.coeff k p Y) j
    simp only [hF.homogeneous _ _ t ht Y hY]
  · funext k
    rw [hfac,hdelta]
  · have hmem : F.factor a Y∈F.factorSpace C :=
      Submodule.subset_span ⟨a,Y,hY,rfl⟩
    funext y
    rw [G.value_eq,F.value_eq,hcoord (F.factor a Y) hmem]
    simp only [hfac,G,F.value_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

end LogCoefficient
end MolecularGround
