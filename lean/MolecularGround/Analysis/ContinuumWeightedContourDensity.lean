module

public import MolecularGround.Analysis.ContinuumContourDensity
public import MolecularGround.Analysis.ContinuumContourPointwise

/-! Exact weighted test jets in exterior Cartesian coordinates. This
links the pointwise estimate to the physical
contour form, using only the radial phase/weight derivative rule. -/

@[expose] public noncomputable section
namespace MolecularGround

def continuumWeightedTestJet (m θ β μp θp βp : ℝ) (dir : R3)
    (v : Option (Fin 3) → ℂ) : Option (Fin 3) → ℂ
  | none => Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*(m:ℂ)^2*star (v none)
  | some i => Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*(m:ℂ)^2*
      (star (v (some i))+((2*μp:ℂ)+Complex.I*((θp-βp:ℝ):ℂ))*(dir i:ℂ)*star (v none))

def continuumWeightedReducedDerivative (m r μp : ℝ) (dir : R3)
    (v : Option (Fin 3) → ℂ) : ℂ :=
  (m:ℂ)*(v none/(r:ℂ)+∑ i : Fin 3,(dir i:ℂ)*v (some i)+(μp:ℂ)*v none)


private theorem continuumWeightedTest_radial_sum (m θ β μp θp βp : ℝ) (dir : R3)
    (v : Option (Fin 3) → ℂ) (hdir : ∑ i : Fin 3,dir i^2=1) :
    (∑ i : Fin 3,(dir i:ℂ)*continuumWeightedTestJet m θ β μp θp βp dir v (some i)) =
      Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*(m:ℂ)^2*
        (star (∑ i : Fin 3,(dir i:ℂ)*v (some i))+
          ((2*μp:ℂ)+Complex.I*((θp-βp:ℝ):ℂ))*star (v none)) := by
  let A := Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*(m:ℂ)^2
  let L := (2*μp:ℂ)+Complex.I*((θp-βp:ℝ):ℂ)
  have hc : (∑ i : Fin 3,(dir i:ℂ)^2)=1 := by exact_mod_cast hdir
  have hstar :
      (∑ i : Fin 3,(dir i:ℂ)*star (v (some i)))=star (∑ i : Fin 3,(dir i:ℂ)*v (some i)) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [star_mul,Complex.star_def,mul_comm]
  calc
    _ = A*((∑ i : Fin 3,(dir i:ℂ)*star (v (some i)))+
          L*star (v none)*(∑ i : Fin 3,(dir i:ℂ)^2)) := by
      rw [Finset.mul_sum]
      simp_rw [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      unfold continuumWeightedTestJet A L
      ring
    _ = _ := by rw [hstar,hc,mul_one]

private theorem continuumWeightedTest_gradient_sum (m θ β μp θp βp : ℝ) (dir : R3)
    (v : Option (Fin 3) → ℂ) :
    (∑ i : Fin 3,continuumWeightedTestJet m θ β μp θp βp dir v (some i)*v (some i)) =
      Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*(m:ℂ)^2*
        ((∑ i : Fin 3,star (v (some i))*v (some i))+
          ((2*μp:ℂ)+Complex.I*((θp-βp:ℝ):ℂ))*star (v none)*
            (∑ i : Fin 3,(dir i:ℂ)*v (some i))) := by
  rw [mul_add]
  simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold continuumWeightedTestJet
  ring

theorem continuumWeightedTest_radial_pair (m r θ β μp θp βp : ℝ) (dir : R3)
    (v : Option (Fin 3) → ℂ) (hr : r≠0) (hdir : ∑ i : Fin 3,dir i^2=1) :
    continuumRadialJetPair r dir (continuumWeightedTestJet m θ β μp θp βp dir v) v =
      Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*
        continuumWeightedRadialProduct μp θp βp ((m:ℂ)*v none)
          (continuumWeightedReducedDerivative m r μp dir v) := by
  unfold continuumRadialJetPair
  rw [continuumWeightedTest_radial_sum m θ β μp θp βp dir v hdir]
  unfold continuumWeightedTestJet continuumWeightedRadialProduct continuumWeightedReducedDerivative
  simp only [star_add,star_mul,star_div₀,Complex.star_def,map_add,map_mul,map_div₀,Complex.conj_ofReal]
  ring

theorem continuumWeightedTest_angular_pair (m θ β μp θp βp : ℝ) (dir : R3)
    (v : Option (Fin 3) → ℂ) (hdir : ∑ i : Fin 3,dir i^2=1) :
    continuumAngularJetPair dir (continuumWeightedTestJet m θ β μp θp βp dir v) v =
      Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)*(m:ℂ)^2*
        continuumAngularJetPair dir (fun i => star (v i)) v := by
  unfold continuumAngularJetPair continuumPhysicalRadialJetPair
  rw [continuumWeightedTest_gradient_sum,continuumWeightedTest_radial_sum m θ β μp θp βp dir v hdir]
  rw [star_sum]
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  have he : (∑ i : Fin 3,star (v (some i))*(dir i:ℂ))=∑ i : Fin 3,(dir i:ℂ)*star (v (some i)) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  change (∑ i : Fin 3,(starRingEnd ℂ) (v (some i))*(dir i:ℂ))=
    ∑ i : Fin 3,(dir i:ℂ)*(starRingEnd ℂ) (v (some i)) at he
  rw [he]
  ring

end MolecularGround
