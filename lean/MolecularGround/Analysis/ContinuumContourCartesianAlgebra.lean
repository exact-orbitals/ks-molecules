module

public import MolecularGround.Analysis.ContinuumContourGeometry
public import MolecularGround.Analysis.ContinuumMolecularContour

/-! The exact Cartesian coefficient matrix of the difference between
the complex contour weak expression and its real radial counterpart.
This is the algebraic identity used to assemble the form on the
existing physical Sobolev space. -/

open scoped BigOperators

@[expose] public noncomputable section

namespace MolecularGround

/-- R and A are radial and angular kinetic coefficient differences; V is
the potential/energy coefficient difference. The old real contour form
is restored by adding back the corresponding real expression. -/
def continuumContourDifferenceMatrix (R A V : ℂ) (r : ℝ) (dir : R3)
    (i j : Option (Fin 3)) : ℂ :=
  match i,j with
  | none,none => R/(r:ℂ)^2 + V
  | none,some j => R*(dir j : ℂ)/(r:ℂ)
  | some i,none => R*(dir i : ℂ)/(r:ℂ)
  | some i,some j =>
      R*(dir i:ℂ)*(dir j:ℂ) +
        A*((if i=j then 1 else 0)-(dir i:ℂ)*(dir j:ℂ))

/-- Exact jet expansion in the three-dimensional physical Cartesian chart.
The bilinear left jet can be evaluated on the complex conjugate of a
test function to recover the sesquilinear representation. -/
theorem continuumContourDifferenceMatrix_pair (R A V : ℂ) (r : ℝ) (dir : R3)
    (w v : Option (Fin 3) → ℂ) (hr : r ≠ 0) :
    (∑ i,∑ j, continuumContourDifferenceMatrix R A V r dir i j * w i * v j) =
      R*(w none/(r:ℂ)+∑ i : Fin 3, (dir i:ℂ)*w (some i))*
        (v none/(r:ℂ)+∑ i : Fin 3, (dir i:ℂ)*v (some i)) +
      A*((∑ i : Fin 3, w (some i)*v (some i))-
        (∑ i : Fin 3, (dir i:ℂ)*w (some i))*(∑ i : Fin 3, (dir i:ℂ)*v (some i))) +
      V*w none*v none := by
  classical
  simp [Fintype.sum_option,continuumContourDifferenceMatrix,Fin.sum_univ_three]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp [hr']
  ring

end MolecularGround
