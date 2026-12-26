module
public import MolecularGround.Analysis.RadialWeight
public import MolecularGround.FormalSolutions
open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
@[expose] public noncomputable section
namespace MolecularGround

section Curve
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : ℝ → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} {s : ℝ}

lemma hasDerivAt_norm_curve (hf : HasDerivAt f v s) (hx : f s ≠ 0) :
    HasDerivAt (fun t => ‖f t‖) (⟪f s,v⟫_ℝ/‖f s‖) s := by
  have h := ((contDiffAt_norm (n:=1) ℝ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hf
  convert h using 1
  · rfl
  · exact (fderiv_norm_apply hx _).symm

lemma hasDerivAt_inv_norm_curve (hf : HasDerivAt f v s) (hx : f s ≠ 0) :
    HasDerivAt (fun t => 1/‖f t‖) (-⟪f s,v⟫_ℝ/‖f s‖^3) s := by
  have hn := norm_ne_zero_iff.2 hx
  have h := (hasDerivAt_norm_curve hf hx).fun_inv hn
  have h' := h.congr_deriv (show _ = -⟪f s,v⟫_ℝ/‖f s‖^3 by field_simp)
  simpa only [one_div] using h'
end Curve

variable {n : ℕ}

lemma hasDerivAt_config_line (X Z : Config n) :
    HasDerivAt (fun t : ℝ => X+t•Z) Z 0 := by
  convert ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add X using 1
  · rfl
  · simp

/-- Normalized electronic velocity has the expected derivative along a tangent
to the full configuration sphere. -/
lemma hasDerivAt_velocity_line (D : ℝ) {X Z : Config n} (hX : X≠0)
    (hXZ : ⟪X,Z⟫_ℝ=0) (j : Fin n) :
    HasDerivAt (fun t : ℝ => (D/‖X+t•Z‖) • pos (X+t•Z) j)
      ((D/‖X‖) • pos Z j) 0 := by
  have hc := hasDerivAt_config_line X Z
  have hn : HasDerivAt (fun t : ℝ => ‖X+t•Z‖) 0 0 := by
    have h := hasDerivAt_norm_curve hc (by simpa using hX)
    simpa [hXZ] using h
  have hD : HasDerivAt (fun t : ℝ => D/‖X+t•Z‖) 0 0 := by
    have h := (hasDerivAt_const (x:=0) D).div hn (by simpa using (norm_ne_zero_iff.2 hX))
    convert h using 1 <;> simp
  have hp := (posL j).hasFDerivAt.comp_hasDerivAt 0 hc
  have hp' : HasDerivAt (fun t : ℝ => pos (X+t•Z) j) (pos Z j) 0 := by
    convert hp using 1
    · funext t; simp [Function.comp_apply,posL_apply]
    · simp [posL_apply]
  convert hD.smul hp' using 1 <;> simp

/-- Directional derivative of the Coulomb phase in the inner direction. The
inner variation is tangent to the normalization sphere. -/
def outerPhaseDirectional (D d : ℝ) (X : Config n) (x : Config 1) (z : R3) : ℝ :=
  ∑ i, (d/‖x‖)*⟪(D/‖X‖) • pos X i - (d/‖x‖) • pos x 0,z⟫_ℝ /
    ‖(D/‖X‖) • pos X i - (d/‖x‖) • pos x 0‖^3

lemma outerPhase_differentiableAt {D d : ℝ} {X : Config n} {x : Config 1}
    (hx : x≠0)
    (hsep : ∀ i, (D/‖X‖) • pos X i ≠ (d/‖x‖) • pos x 0) :
    DifferentiableAt ℝ (outerPhase D d X) x := by
  have hv : DifferentiableAt ℝ (fun x : Config 1 => (d/‖x‖) • pos x 0) x :=
    by
      have h1 : DifferentiableAt ℝ (fun y : Config 1 => d/‖y‖) x := by
        have hnorm : DifferentiableAt ℝ (fun y : Config 1 => ‖y‖) x := (contDiffAt_norm (n:=1) ℝ hx).differentiableAt (by simp)
        rw [show (fun y : Config 1 => d/‖y‖)=(fun y=>d*(‖y‖)⁻¹) by funext y; exact div_eq_mul_inv ..]
        exact (differentiableAt_const (𝕜:=ℝ) d).mul (hnorm.fun_inv (norm_ne_zero_iff.2 hx))
      have h2 : DifferentiableAt ℝ (fun y : Config 1 => pos y 0) x := by
        convert (posL (0:Fin 1)).differentiableAt (x:=x) using 1
        funext y; simp [posL_apply]
      exact h1.smul h2
  unfold outerPhase
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fun y : Config 1 => (D/‖X‖) • pos X i - (d/‖y‖) • pos y 0) x :=
    (differentiableAt_const (𝕜:=ℝ) ((D/‖X‖) • pos X i)).sub hv
  have h2 := (((contDiffAt_norm (n:=1) ℝ (sub_ne_zero.2 (hsep i))).differentiableAt (by simp)).comp x h1)
  have hn : ‖(D/‖X‖) • pos X i - (d/‖x‖) • pos x 0‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hsep i))
  have hdv : DifferentiableAt ℝ (fun y : Config 1 => ‖(D/‖X‖) • pos X i - (d/‖y‖) • pos y 0‖) x := h2
  simpa only [one_div] using hdv.fun_inv hn

lemma outerPhase_fderiv_tangent {D d : ℝ} {X : Config n} {x Z : Config 1}
    (hx : x≠0) (hXZ : ⟪x,Z⟫_ℝ=0)
    (hsep : ∀ i, (D/‖X‖) • pos X i ≠ (d/‖x‖) • pos x 0) :
    fderiv ℝ (outerPhase D d X) x Z = outerPhaseDirectional D d X x (pos Z 0) := by
  have hV := hasDerivAt_velocity_line d hx hXZ 0
  have hn (i : Fin n) : HasDerivAt (fun t : ℝ =>
      1/‖(D/‖X‖) • pos X i-(d/‖x+t•Z‖) • pos (x+t•Z) 0‖)
      ((d/‖x‖)*⟪(D/‖X‖) • pos X i-(d/‖x‖) • pos x 0,pos Z 0⟫_ℝ /
        ‖(D/‖X‖) • pos X i-(d/‖x‖) • pos x 0‖^3) 0 := by
    have h := hV.const_sub ((D/‖X‖) • pos X i)
    have hi := hasDerivAt_inv_norm_curve h (by simpa using sub_ne_zero.2 (hsep i))
    simpa only [zero_smul,add_zero,inner_neg_right,real_inner_smul_right,neg_neg] using hi
  have hsum := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => hn i
  have hdif := (outerPhase_differentiableAt hx hsep).hasFDerivAt
  have hline : HasFDerivAt (outerPhase D d X) (fderiv ℝ (outerPhase D d X) x) (x+(0:ℝ)•Z) := by simpa using hdif
  have hcomp := hline.comp_hasDerivAt 0 (hasDerivAt_config_line x Z)
  exact hcomp.unique hsum

/-- If one outer block varies in a direction orthogonal to it and the inner
velocity, the derivative of the inner directional derivative is strictly positive.
The global normalization has zero first variation: no explicit rotation curve
or normalization of the perturbed outer block is needed. -/
lemma outerPhaseDirectional_outer_derivative {D d : ℝ} {X Z : Config n} {x : Config 1}
    {z : R3} (hX : X≠0) (hx : x≠0) (hXZ : ⟪X,Z⟫_ℝ=0) (j : Fin n)
    (hz : ∀ i, pos Z i = if i=j then z else 0)
    (hzX : ⟪pos X j,z⟫_ℝ=0) (hzx : ⟪pos x 0,z⟫_ℝ=0)
    (hsep : ∀ i, (D/‖X‖) • pos X i ≠ (d/‖x‖) • pos x 0) :
    HasDerivAt (fun t : ℝ => outerPhaseDirectional D d (X+t•Z) x z)
      ((d/‖x‖)*(D/‖X‖)*‖z‖^2 /
        ‖(D/‖X‖) • pos X j-(d/‖x‖) • pos x 0‖^3) 0 := by
  let a := fun i : Fin n => (D/‖X‖) • pos X i-(d/‖x‖) • pos x 0
  have hV (i : Fin n) := (hasDerivAt_velocity_line D hX hXZ i).sub_const ((d/‖x‖) • pos x 0)
  have hN (i : Fin n) : HasDerivAt (fun t : ℝ =>
      ‖(D/‖X+t•Z‖) • pos (X+t•Z) i-(d/‖x‖) • pos x 0‖) 0 0 := by
    have hd := hasDerivAt_norm_curve (hV i) (by simpa using sub_ne_zero.2 (hsep i))
    have he : ⟪a i,(D/‖X‖) • pos Z i⟫_ℝ=0 := by
      rw [hz]
      split_ifs with hi
      · subst i
        simp [a,real_inner_smul_right,inner_sub_left,real_inner_smul_left,hzX,hzx]
      · simp
    simpa [a,he] using hd
  have hI (i : Fin n) : HasDerivAt (fun t : ℝ =>
      ⟪(D/‖X+t•Z‖) • pos (X+t•Z) i-(d/‖x‖) • pos x 0,z⟫_ℝ)
      (⟪(D/‖X‖) • pos Z i,z⟫_ℝ) 0 := by
    have h := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt 0 (hV i)
    convert h using 1
    · funext t; simp [Function.comp_apply,real_inner_comm]
    · simp [real_inner_comm,real_inner_smul_right]
  have hterm (i : Fin n) : HasDerivAt (fun t : ℝ =>
      (d/‖x‖)*⟪(D/‖X+t•Z‖) • pos (X+t•Z) i-(d/‖x‖) • pos x 0,z⟫_ℝ /
        ‖(D/‖X+t•Z‖) • pos (X+t•Z) i-(d/‖x‖) • pos x 0‖^3)
      ((d/‖x‖)*⟪(D/‖X‖) • pos Z i,z⟫_ℝ/‖a i‖^3) 0 := by
    have hD := ((hI i).const_mul (d/‖x‖)).div ((hN i).pow 3)
      (by simpa using pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hsep i))))
    convert hD using 1
    simp [a,Pi.pow_apply]
    <;> field_simp [norm_ne_zero_iff.2 (sub_ne_zero.2 (hsep i))] <;> ring
  have hs := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => hterm i
  refine hs.congr_deriv ?_
  simp only [hz,real_inner_smul_left]
  rw [Finset.sum_eq_single j]
  · simp [a,real_inner_self_eq_norm_sq]
    ring
  · intro i _ hi
    simp [hi]
  · simp


lemma exists_perpendicular_two (a b : R3) : ∃ z : R3, z ≠ 0 ∧
    ⟪a,z⟫_ℝ=0 ∧ ⟪b,z⟫_ℝ=0 := by
  let f : R3 →ₗ[ℝ] ℝ × ℝ := (innerSL ℝ a).toLinearMap.prod (innerSL ℝ b).toLinearMap
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro h
    have hi := LinearMap.ker_eq_bot.1 h
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    have h3 : Module.finrank ℝ R3=3 := by simp [R3]
    have h2 : Module.finrank ℝ (ℝ×ℝ)=2 := by simp [Module.finrank_prod]
    omega
  obtain ⟨z,hz,hz0⟩ := (Submodule.ne_bot_iff _).1 hker
  have he : f z=0 := hz
  exact ⟨z,hz0,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- The phase has no open set of critical points. Infinitesimally varying a single
outer block in a direction perpendicular to that block and the inner direction
is sufficient; this avoids constructing an explicit rotation. -/
theorem exists_outerPhase_noncritical (hn : 1≤n) {D d : ℝ} (hD : 0<D) (hd : 0<d)
    {W : Set (Config n × Config 1)} (hW : IsOpen W) (hne : W.Nonempty)
    (hsep : ∀ p ∈ W, p.1≠0 ∧ p.2≠0 ∧
      ∀ i, (D/‖p.1‖) • pos p.1 i ≠ (d/‖p.2‖) • pos p.2 0) :
    ∃ p ∈ W, fderiv ℝ (outerPhase D d p.1) p.2 ≠ 0 := by
  by_contra! hcritical
  obtain ⟨⟨X,x⟩,hp⟩ := hne
  obtain ⟨hX,hx,hS⟩ := hsep (X,x) hp
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨z,hz,hzX,hzx⟩ := exists_perpendicular_two (pos X j) (pos x 0)
  let Z : Config n := WithLp.toLp 2 (fun p => if p.1=j then z p.2 else 0)
  let v : Config 1 := WithLp.toLp 2 (fun p => z p.2)
  have hZ (i : Fin n) : pos Z i = if i=j then z else 0 := by
    ext k
    by_cases hi : i=j <;> simp [pos,Z,hi]
  have hv : pos v 0=z := by ext k; rfl
  have hXZ : ⟪X,Z⟫_ℝ=0 := by
    rw [inner_eq_sum_pos,Finset.sum_eq_single j]
    · simp [hZ,hzX]
    · intro i _ hi
      simp [hZ,hi]
    · simp
  have hxv : ⟪x,v⟫_ℝ=0 := by
    rw [inner_eq_sum_pos,Fin.sum_univ_one,hv,hzx]
  have hcurve : Continuous (fun t : ℝ => (X+t•Z,x)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, (X+t•Z,x) ∈ W :=
    (hW.preimage hcurve).mem_nhds (by simpa using hp)
  have he : (fun t : ℝ => outerPhaseDirectional D d (X+t•Z) x z) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hloc] with t ht
    have hc := hcritical _ ht
    have hs := (hsep _ ht).2.2
    rw [← hv,← outerPhase_fderiv_tangent hx hxv hs,hc,ContinuousLinearMap.zero_apply]
  have hderiv := outerPhaseDirectional_outer_derivative hX hx hXZ j hZ hzX hzx hS
  have hh := he.deriv_eq
  rw [hderiv.deriv,deriv_const] at hh
  have hpos : 0 < (d/‖x‖)*(D/‖X‖)*‖z‖^2 /
      ‖(D/‖X‖) • pos X j-(d/‖x‖) • pos x 0‖^3 := by
    have := norm_pos_iff.2 hx
    have := norm_pos_iff.2 hX
    have := norm_pos_iff.2 hz
    have := norm_pos_iff.2 (sub_ne_zero.2 (hS j))
    positivity
  exact hpos.ne' hh


end MolecularGround
