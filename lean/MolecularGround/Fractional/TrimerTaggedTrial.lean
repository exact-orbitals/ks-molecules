module

public import MolecularGround.Fractional.TrimerVacancyFiber

/-! Tagging one electron in the six-term localized spinor. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen

namespace AtomicTrial

variable {D R K : ℝ} (T : AtomicTrial R K) (g : EquilateralTrimer D)
variable (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

def siteOrder (a : Fin 3 × Bool) : Fin 3 → Fin 3 :=
  Fin.cons a.1 (occupiedSites a)

lemma siteOrder_bijective (a : Fin 3 × Bool) : Function.Bijective (siteOrder a) := by
  apply Finite.injective_iff_bijective.mp
  suffices h : ∀ a : Fin 3 × Bool, ∀ i j : Fin 3, siteOrder a i = siteOrder a j → i = j from
    fun i j => h a i j
  decide

lemma tagged_product (a : Fin 3 × Bool) (x : R3) (y : Config 2) :
    T.product g (siteOrder a) (putAt 0 x y) =
      T.site (g.position a.1) x * T.ionProduct g (occupiedSites a) y := by
  have h (j : Fin 2) : pos (putAt 0 x y) j.succ = pos y j := by
    have he : oneLeaves (0 : Fin 3) (.inr j) = j.succ := by fin_cases j <;> decide
    rw [← he]
    exact (oneLeaves (0 : Fin 3)).pos_join_inr (oneAt x) y j
  unfold product ionProduct cellProbe
  rw [Fin.prod_univ_succ]
  simp only [siteOrder, Fin.cons_zero, Fin.cons_succ, pos_putAt, h]

def localizedSpinor (z : Config 3) :=
  (1/√6 : ℝ) • ∑ i : Fin 3,
    (T.product g (siteOrder (i,false)) z • v (i,false) -
      T.product g (siteOrder (i,true)) z • v (i,true))

lemma tagged_spinor (x : R3) (y : Config 2) :
    √3 • T.localizedSpinor g v (putAt 0 x y) =
      ∑ i : Fin 3, T.translate (g.position i) x • ((1/√2 : ℝ) •
        (T.orderedSpin g v (i,false) y - T.orderedSpin g v (i,true) y)) := by
  have hs : √3 * (1/√6) = 1/√2 := by
    rw [show (6:ℝ) = 3*2 by norm_num,Real.sqrt_mul (by norm_num)]
    field_simp
  rw [localizedSpinor,smul_smul,hs,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tagged_product,tagged_product,mul_smul,mul_smul,orderedSpin,orderedSpin,
    site,Complex.coe_smul,Complex.coe_smul]
  rw [← smul_sub,smul_comm]

def localizedFiber (hv : ∀ a, ‖v a‖ = 1) (x : R3) : TaggedSpace 2 :=
  ∑ i, T.translate (g.position i) x • T.vacancyFiber g v hv i

include hv in
lemma localizedFiber_coe (x : R3) : ∀ᵐ y, T.localizedFiber g v hv x y =
    √3 • T.localizedSpinor g v (putAt 0 x y) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => T.translate (g.position i) x • T.vacancyFiber g v hv i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (T.translate (g.position i) x)
      (T.vacancyFiber g v hv i)), ae_all_iff.mpr (T.vacancyFiber_coe g v hv)] with y hy hs hu
  rw [localizedFiber,hy,Finset.sum_apply,tagged_spinor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs i,Pi.smul_apply,hu i]

include hv in
lemma localizedFiber_norm (hD : 2*R ≤ D) (x : R3) :
    ‖T.localizedFiber g v hv x‖ ^ 2 = ∑ i, (T.translate (g.position i) x)^2 := by
  rw [localizedFiber,← real_inner_self_eq_norm_sq,
    (T.vacancyFiber_orthonormal g v hv hD).inner_sum]
  simp only [conj_trivial,sq]

include hv in
lemma localizedFiber_floor (hD : 2*R ≤ D) (x : R3) (i : Fin 3) :
    T.translate (g.position i) x ≤ ‖T.localizedFiber g v hv x‖ := by
  have hh := real_inner_le_norm (T.vacancyFiber g v hv i) (T.localizedFiber g v hv x)
  have ho := T.vacancyFiber_orthonormal g v hv hD
  unfold localizedFiber at *
  rwa [ho.inner_right_sum _ (Finset.mem_univ i),ho.norm_eq_one,one_mul] at hh

include hv in
lemma localizedSpinor_mem : MemLp (T.localizedSpinor g v) 2 volume := by
  have h (a : Fin 3 × Bool) :
      MemLp (fun z => T.product g (siteOrder a) z • v a) 2 volume := by
    have hh := T.product_mem g (siteOrder a)
    exact hh.of_le (hh.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun x => by simp [norm_smul,hv])
  exact (memLp_finsetSum Finset.univ fun i => fun _ =>
    (h (i,false)).sub (h (i,true))).const_smul (1/√6 : ℝ)

include hv in
lemma localizedSpinor_slice (hD : 2*R ≤ D) (x : R3) :
    3 * (∫ y, ‖T.localizedSpinor g v (putAt 0 x y)‖^2) =
      ∑ i, (T.translate (g.position i) x)^2 := by
  rw [← T.localizedFiber_norm g v hv hD,← integral_const_mul]
  let f := T.localizedFiber g v hv x
  have hh := toReal_eLpNorm_sq (Lp.memLp f)
  rw [← Lp.norm_toLp _ (Lp.memLp f), Lp.toLp_coeFn] at hh
  refine (integral_congr_ae ?_).trans hh.symm
  filter_upwards [T.localizedFiber_coe g v hv x] with y hy
  unfold f
  rw [hy,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (by norm_num)]

include hv in
lemma localizedSpinor_norm (hD : 2*R ≤ D) :
    (∫ z, ‖T.localizedSpinor g v z‖^2) = 1 := by
  have hf := (T.localizedSpinor_mem g v hv).norm.integrable_sq
  obtain ⟨-,h₁,h₂⟩ := (oneLeaves (0:Fin 3)).integral_join hf
  have hh : (∫ x, ∫ y, ‖T.localizedSpinor g v (putAt 0 x y)‖^2) =
      ∫ z, ‖T.localizedSpinor g v z‖^2 := by
    rw [← h₂,← measurePreserving_oneAt.map_eq,
      integral_map measurePreserving_oneAt.measurable.aemeasurable
        (by rw [measurePreserving_oneAt.map_eq];exact h₁.aestronglyMeasurable)]
    rfl
  have hi : 3 * (∫ z, ‖T.localizedSpinor g v z‖^2) = 3 := by
    rw [← hh,← integral_const_mul]
    simp_rw [T.localizedSpinor_slice g v hv hD]
    rw [integral_finsetSum _ fun i _ => (T.translated_test (g.position i)).memLp.integrable_sq]
    simp [T.translated_norm]
  linarith

end AtomicTrial

end MolecularGround.Fractional.Trimer
