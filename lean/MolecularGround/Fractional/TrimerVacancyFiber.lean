module

public import MolecularGround.Fractional.TrimerOrthogonalFiber
public import MolecularGround.Fractional.TrimerIonProductGap

/-! Ordered spectator products with arbitrary unit spin amplitudes. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen

namespace AtomicTrial

variable {D R K : ℝ} (T : AtomicTrial R K) (g : EquilateralTrimer D)

abbrev SpinAmplitude := EuclideanSpace ℂ (Spins 3)

def occupiedSites (a : Fin 3 × Bool) (j : Fin 2) : Fin 3 :=
  a.1.succAbove (if a.2 then j.rev else j)

lemma occupiedSites_injective : Function.Injective occupiedSites := by
  suffices h : ∀ a b : Fin 3 × Bool, occupiedSites a 0 = occupiedSites b 0 →
      occupiedSites a 1 = occupiedSites b 1 → a = b from
    fun a b hab => h a b (congrFun hab _) (congrFun hab _)
  decide

variable (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

def orderedSpin (a : Fin 3 × Bool) (x : Config 2) :=
  T.ionProduct g (occupiedSites a) x • v a

include hv in
lemma orderedSpin_mem (a : Fin 3 × Bool) : MemLp (T.orderedSpin g v a) 2 volume := by
  have h := T.ionProduct_mem g (occupiedSites a)
  exact h.of_le (h.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (ae_of_all _ fun x => by simp [orderedSpin,norm_smul,hv])

def orderedFiber (hv : ∀ a, ‖v a‖ = 1) (a : Fin 3 × Bool) : TaggedSpace 2 :=
  (T.orderedSpin_mem g v hv a).toLp _

include hv in
theorem orderedFiber_orthonormal (hD : 2*R ≤ D) :
    Orthonormal ℝ (T.orderedFiber g v hv) := by
  constructor
  · intro a
    have hh : ‖T.orderedFiber g v hv a‖ ^ 2 = 1 := by
      rw [orderedFiber,Lp.norm_toLp,toReal_eLpNorm_sq (T.orderedSpin_mem g v hv a)]
      simpa only [orderedSpin,norm_smul,hv,mul_one] using T.ionProduct_norm g (occupiedSites a)
    nlinarith [norm_nonneg (T.orderedFiber g v hv a)]
  intro a b hab
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (occupiedSites_injective.ne hab)
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(T.orderedSpin_mem g v hv a).coeFn_toLp,
    (T.orderedSpin_mem g v hv b).coeFn_toLp] with x ha hb
  rw [orderedFiber,orderedFiber,ha,hb,orderedSpin,orderedSpin]
  by_cases h₁ : T.ionProduct g (occupiedSites a) x = 0
  · simp [h₁]
  by_cases h₂ : T.ionProduct g (occupiedSites b) x = 0
  · simp [h₂]
  have hd := dist_triangle_left (g.position (occupiedSites a i))
    (g.position (occupiedSites b i)) (pos x i)
  rw [g.equilateral _ _ hi] at hd
  linarith [T.ionProduct_support g _ h₁ i,T.ionProduct_support g _ h₂ i]

/-- The reversed ordering carries the spectator exchange sign. The tag deletion
sign and spin permutation can both be included in the unit amplitude. -/
def vacancyFiber (hv : ∀ a, ‖v a‖ = 1) (i : Fin 3) : TaggedSpace 2 :=
  (1/√2 : ℝ) • (T.orderedFiber g v hv (i,false) - T.orderedFiber g v hv (i,true))

include hv in
theorem vacancyFiber_orthonormal (hD : 2*R ≤ D) :
    Orthonormal ℝ (T.vacancyFiber g v hv) := by
  have ho := orthonormal_iff_ite.mp (T.orderedFiber_orthonormal g v hv hD)
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [vacancyFiber,vacancyFiber,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    inner_sub_right,inner_sub_right,ho,ho,ho,ho]
  by_cases hij : i = j
  · subst j
    simp
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · simp [hij]

include hv in
lemma vacancyFiber_coe (i : Fin 3) :
    ∀ᵐ x, T.vacancyFiber g v hv i x = (1/√2 : ℝ) •
      (T.orderedSpin g v (i,false) x - T.orderedSpin g v (i,true) x) := by
  unfold vacancyFiber
  filter_upwards [Lp.coeFn_smul (1/√2 : ℝ)
      (T.orderedFiber g v hv (i,false) - T.orderedFiber g v hv (i,true)),
    Lp.coeFn_sub (T.orderedFiber g v hv (i,false)) (T.orderedFiber g v hv (i,true)),
    (T.orderedSpin_mem g v hv (i,false)).coeFn_toLp,
    (T.orderedSpin_mem g v hv (i,true)).coeFn_toLp] with x hx hs ha hb
  rw [hx,Pi.smul_apply,hs,Pi.sub_apply,orderedFiber,orderedFiber,ha,hb]

end AtomicTrial

end MolecularGround.Fractional.Trimer
