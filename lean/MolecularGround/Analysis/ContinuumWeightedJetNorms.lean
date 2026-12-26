module

public import MolecularGround.Analysis.ContinuumWeightedPrincipalIdentity

@[expose] public noncomputable section
namespace MolecularGround

def continuumWeightedRightJet (m μp : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ) :
    Option (Fin 3)→ℂ
  | none => (m:ℂ)*v none
  | some i => (m:ℂ)*(v (some i)+(μp:ℂ)*(dir i:ℂ)*v none)

theorem continuumWeightedRight_radial (m r μp : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hdir : ∑ i : Fin 3,dir i^2=1) :
    continuumWeightedReducedDerivative 1 r 0 dir (continuumWeightedRightJet m μp dir v)=
      continuumWeightedReducedDerivative m r μp dir v := by
  have hd : (∑ i : Fin 3,(dir i:ℂ)^2)=1 := by exact_mod_cast hdir
  unfold continuumWeightedReducedDerivative continuumWeightedRightJet
  simp only [Complex.ofReal_one,Complex.ofReal_zero,zero_mul,one_mul,add_zero]
  have hsum : ∑ i : Fin 3,(dir i:ℂ)*((m:ℂ)*(v (some i)+(μp:ℂ)*(dir i:ℂ)*v none)) =
      (m:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*v (some i))+
        (m:ℂ)*(μp:ℂ)*v none*(∑ i : Fin 3,(dir i:ℂ)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum,hd]
  ring

theorem continuumWeightedRight_angular (m r μp : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hdir : ∑ i : Fin 3,dir i^2=1) :
    continuumWeightedAngularSq r 1 dir (continuumWeightedRightJet m μp dir v)=
      continuumWeightedAngularSq r m dir v := by
  let w := continuumWeightedRightJet m μp dir v
  have hsplitV := continuum_angular_energy_split (fun i : Fin 3 => dir i) (fun i => v (some i)) hdir
  have hsplitW := continuum_angular_energy_split (fun i : Fin 3 => dir i) (fun i => w (some i)) hdir
  simp only [Complex.real_smul] at hsplitV hsplitW
  have hp (i j : Fin 3) : (dir i:ℂ)*w (some j)-(dir j:ℂ)*w (some i)=
      (m:ℂ)*((dir i:ℂ)*v (some j)-(dir j:ℂ)*v (some i)) := by
    unfold w continuumWeightedRightJet
    ring
  simp_rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum] at hsplitW
  have heq : ((∑ i : Fin 3,‖w (some i)‖^2)-‖∑ i : Fin 3,(dir i:ℂ)*w (some i)‖^2) =
      m^2*((∑ i : Fin 3,‖v (some i)‖^2)-‖∑ i : Fin 3,(dir i:ℂ)*v (some i)‖^2) := by
    nlinarith [congrArg (fun a : ℝ => m^2*a) hsplitV,hsplitW]
  unfold continuumWeightedAngularSq
  change r^2*1^2* _ = _
  rw [heq]
  ring

end MolecularGround
