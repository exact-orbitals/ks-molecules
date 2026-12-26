module
public import MolecularGround.Analysis.PairCoordinateCommonAE
public import MolecularGround.Analysis.PairLowerPhysical
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

/-- A normalized higher tag acting on finite coordinates splits
exactly into a scalar differential term times the fixed spectator vector
and a scalar value times the multipole times that vector. The
derivative acts on the angular/log parameters only. -/
lemma normalizedHigherTag_coordinate_sum {k q N : ℕ} (mol : Molecule)
    (D : ℝ) (p : ℕ) (hp : 2 ≤ p) (y : Fin q → R3)
    {C : Set (Config k)} {γ : Config k → ℝ} (hγ : IsConeExponent C γ)
    (j : ℤ) (l : ℝ) (b : ℝ → Config k → ℂ)
    (c : Fin N → ℝ → Config k → ℂ) (v : Fin N → ℂ)
    {X : Config k} (hX : X∈C) (hXn : ‖X‖=1)
    (hb : ∀ z Y,Y∈C  →  b z Y=∑ a,c a z Y*v a)
    (hc : ∀ a,ContDiffOn ℝ ∞ (fun Y=>c a (l+Real.log ‖Y‖) Y) C) :
    normalizedHigherTag mol p y γ j l b X=
      ∑ a,normalizedHigherTag mol p y γ j l (c a) X*v a := by
  let f := fun Y=>b (l+Real.log ‖Y‖) Y
  have hf : ContDiffOn ℝ ∞ f C :=
    (ContDiffOn.sum (s:=Finset.univ) fun a _=>(hc a).mul (show ContDiffOn ℝ ∞ (fun _ : Config k=>v a) C from contDiffOn_const)).congr
      (fun Y hY=>hb _ Y hY)
  have he : seriesTerm γ j b l =ᶠ[𝓝 X]
      fun Y=>∑ a,seriesTerm γ j (c a) l Y*v a := by
    filter_upwards [hγ.cone.isOpen.mem_nhds hX] with Y hY
    simp only [seriesTerm,hb _ _ hY,Complex.real_smul,Finset.mul_sum,mul_assoc]
  have hcs (a : Fin N) : ContDiffOn ℝ ∞ (seriesTerm γ j (c a) l) C := by
    refine ((seriesLogAmplitude_smooth hγ (j:ℝ) l).exp.smul (hc a)).congr ?_
    intro Y hY
    change seriesTerm γ j (c a) l Y = Real.exp (seriesLogAmplitude γ (j:ℝ) l Y) • c a (l+Real.log ‖Y‖) Y
    rw [seriesLogAmplitude_exp _ _ (hγ.cone.ne_zero Y hY)]
    rfl
  have hbase := tagOperator_geTwo_seriesTerm_unit mol D p hp y hγ j l b hX hXn hf
  change (Real.exp (-(l*γ X)))⁻¹ • mol.tagOperator D p y (seriesTerm γ j b l) X =
    normalizedHigherTag mol p y γ j l b X at hbase
  have hsum : mol.tagOperator D p y (fun Y=>∑ a,seriesTerm γ j (c a) l Y*v a) X =
      ∑ a,mol.tagOperator D p y (seriesTerm γ j (c a) l) X*v a := by
    rw [tagOperator_eq_differential,tagDifferential_sum_mul D p v hγ.cone.isOpen hX
      (fun a _=>hcs a)]
    simp only [Complex.real_smul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [tagOperator_eq_differential]
    simp only [Complex.real_smul]
    ring
  rw [←hbase,tagOperator_congr he,hsum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have ha := tagOperator_geTwo_seriesTerm_unit mol D p hp y hγ j l (c a) hX hXn (hc a)
  change (Real.exp (-(l*γ X)))⁻¹ • mol.tagOperator D p y (seriesTerm γ j (c a) l) X =
    normalizedHigherTag mol p y γ j l (c a) X at ha
  rw [←ha]
  simp only [Complex.real_smul]
  ring

end MolecularGround
