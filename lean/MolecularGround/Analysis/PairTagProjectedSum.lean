module
public import MolecularGround.Analysis.PairFamilySource
public import MolecularGround.Analysis.PairAdmissibleSource
open Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ} {mol : Molecule} {D d q : ℝ} {C : Set (Config m)}
variable {V : Set (Config m×Config 1)}
variable {f : (Config m×Config 1)×ℝ→ℝ→ℂ}
variable {c : ℕ → Config m×Config 1→PairLogPolynomial}
variable {φ w : R3→ℂ}

/-- A series of tags may be integrated term by term against `w`, since a tag depends on the
position of the electron that stays only through one multipole. -/
lemma hasSum_integral_normalizedHigherTag (hφ : MemLp φ 2 volume) (hq : 0<q) (hw : HasWeight q w)
    {k : ℕ} {K : Set (Config k)} (hK : IsDirectionCone K) {X : Config k} (hX : X∈K) {h : ℕ} (hh : 2≤h)
    (γ : Config k→ℝ) (p : ℕ→ℤ) (l t : ℝ) (b : ℕ→ℝ → Config k → ℂ) {z : ℂ} {v : Config 1→ℂ}
    (hz : HasSum (fun n : ℕ=>(t^n:ℝ) • b n l X) z)
    (hv : ∀ y : Config 1,HasSum (fun n : ℕ=>(t^n:ℝ) • normalizedHigherTag mol h (pos y) γ (p n) l (b n) X) (v y)) :
    HasSum (fun n : ℕ=>(t^n:ℝ) • ∫ y,inner ℂ (φ y)
        (normalizedHigherTag mol h (fun _ : Fin 1=>y) γ (p n) l (b n) X*w y))
      (∫ y,inner ℂ (φ y) (v (oneConfig y)*w y)) := by
  have hh' := hasSum_integral_inner_affine hφ hq hw (tagMultipole_growth (q:=1) mol hK hX (h:=h-1) (by omega))
    (fun n y=>by rw [normalizedHigherTag_sub mol h (pos y) (pos 0),smul_add,mul_smul_comm]) hz hv
  convert hh' using 1
  funext n
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pos_oneConfig_eq,RCLike.inner_apply,Complex.real_smul]
  ring

/-- Exact termwise inner tag projection at the unit directions.
The spectator integration uses its affine dependence on the
multipole, not an unjustified pointwise-to-integral interchange. -/
theorem HasPairExpansion.innerTag_projectedSum (hD : 0<D) (hd : 0<d) (hV : IsOpen V)
    (hV' : V⊆pairNonparallel m) {h : ℕ} (hh : 2≤h) (j : ℤ)
    (hf : IsPairAdmissiblePolynomial V (d/D) f 0)
    (hc : HasPairExpansion V D d f c) (hφ : MemLp φ 2 volume)
    (hq : 0<q) (hw : HasWeight q w) {a : Config m×Config 1} (ha : a∈V) (ha' : ‖a.2‖=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,
      HasSum (fun n : ℕ=>(t^n:ℝ) • ∫ y,inner ℂ (φ y)
        (normalizedHigherTag mol h (fun _ : Fin 1=>y) (tagExponent mol 1 d) (n+j)
          (pairCharacteristicInnerLog D d τ t)
          (fun r Y=>pairLogEval r (pairCharacteristicOuterLog D d τ t) (c n (a.1,Y))) a.2*w y))
        (Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) •
          ∫ y,inner ℂ (φ y) (pairInnerTag mol D d h (fun _ : Fin 1=>y)
            (tagExponent mol 1 d) j f (a,t) τ*w y)) := by
  have hγ := (isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl).smooth
  obtain ⟨R,hR,hTag⟩ := hc.innerTag (mol:=mol) hD hd hV hV' hγ hh j hf ha ha'
  filter_upwards [Ioo_mem_nhdsGT hR,hc.eventually_hasSum ha] with t ht hsum τ
  convert hasSum_integral_normalizedHigherTag (mol:=mol) hφ hq hw isDirectionCone_single (hV' ha).2.1 hh _ (fun n=>n+j) (pairCharacteristicInnerLog D d τ t) t
    (fun n r Y=>pairLogEval r (pairCharacteristicOuterLog D d τ t) (c n (a.1,Y)))
    (hsum τ) (fun y=>hTag t ht.1 ht.2 τ (pos y)) using 1
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pos_oneConfig_eq,RCLike.inner_apply,Complex.real_smul]
  ring

/-- The corresponding exact outer tag projection. -/
theorem HasPairExpansion.outerTag_projectedSum (hC : IsDirectionCone C)
    (hD : 0<D) (hd : 0<d) (hV : IsOpen V)
    (hV' : V⊆pairNonparallel m) (hVC : ∀ a∈V,a.1∈C)
    {h : ℕ} (hh : 2≤h) (j : ℤ)
    (hf : IsPairAdmissiblePolynomial V (d/D) f 0)
    (hc : HasPairExpansion V D d f c) (hφ : MemLp φ 2 volume)
    (hq : 0<q) (hw : HasWeight q w) {a : Config m×Config 1} (ha : a∈V) (ha' : ‖a.1‖=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,
      HasSum (fun n : ℕ=>(t^n:ℝ) • ∫ y,inner ℂ (φ y)
        (normalizedHigherTag mol h (fun _ : Fin 1=>y) (tagExponent mol 2 D) (j-n)
          (pairCharacteristicOuterLog D d τ t)
          (fun r Y=>pairLogEval (pairCharacteristicInnerLog D d τ t) r (c n (Y,a.2))) a.1*w y))
        (Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) •
          ∫ y,inner ℂ (φ y) (pairOuterTag mol D d h (fun _ : Fin 1=>y)
            (tagExponent mol 2 D) j f (a,t) τ*w y)) := by
  have hγ := (isConeExponent_tagExponent mol 2 D hC (one_le_of_mem_pairNonparallel (hV' ha))).smooth
  obtain ⟨R,hR,hTag⟩ := hc.outerTag (mol:=mol) hC hD hd hV hV' hVC hγ hh j hf ha ha'
  filter_upwards [Ioo_mem_nhdsGT hR,hc.eventually_hasSum ha] with t ht hsum τ
  convert hasSum_integral_normalizedHigherTag (mol:=mol) hφ hq hw hC (hVC a ha) hh _ (fun n=>j-n) (pairCharacteristicOuterLog D d τ t) t
    (fun n r Y=>pairLogEval (pairCharacteristicInnerLog D d τ t) r (c n (Y,a.2)))
    (hsum τ) (fun y=>hTag t ht.1 ht.2 τ (pos y)) using 1
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pos_oneConfig_eq,RCLike.inner_apply,Complex.real_smul]
  ring

end MolecularGround
