module
public import MolecularGround.Analysis.ContinuumContourDensity
@[expose] public noncomputable section
namespace MolecularGround

def continuumWarpJet (L K : ℂ) (dir : R3) (v : Option (Fin 3)→ℂ) : Option (Fin 3)→ℂ
  | none => L*v none
  | some i => L^2*v (some i)+K*(dir i:ℂ)

theorem continuumWarpJet_radial_sum (L K : ℂ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hdir : ∑ i : Fin 3,dir i^2=1) :
    (∑ i : Fin 3,(dir i:ℂ)*continuumWarpJet L K dir v (some i)) =
      L^2*(∑ i : Fin 3,(dir i:ℂ)*v (some i))+K := by
  have hc : (∑ i : Fin 3,(dir i:ℂ)^2)=1 := by exact_mod_cast hdir
  calc
    _ = L^2*(∑ i : Fin 3,(dir i:ℂ)*v (some i))+K*(∑ i : Fin 3,(dir i:ℂ)^2) := by
      simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold continuumWarpJet
      ring
    _ = _ := by rw [hc,mul_one]

theorem continuumWarpJet_angular_pair (L K₀ K₁ : ℂ) (dir : R3)
    (w v : Option (Fin 3)→ℂ) (hdir : ∑ i : Fin 3,dir i^2=1) :
    continuumAngularJetPair dir (continuumWarpJet L K₀ dir w) (continuumWarpJet L K₁ dir v) =
      L^4*continuumAngularJetPair dir w v := by
  have hc : (∑ i : Fin 3,(dir i:ℂ)^2)=1 := by exact_mod_cast hdir
  have hGrad : (∑ i : Fin 3,continuumWarpJet L K₀ dir w (some i)*continuumWarpJet L K₁ dir v (some i)) =
      L^4*(∑ i : Fin 3,w (some i)*v (some i))+
      L^2*K₁*(∑ i : Fin 3,(dir i:ℂ)*w (some i))+
      L^2*K₀*(∑ i : Fin 3,(dir i:ℂ)*v (some i))+
      K₀*K₁ := by
    calc
      _ = L^4*(∑ i : Fin 3,w (some i)*v (some i))+
          L^2*K₁*(∑ i : Fin 3,(dir i:ℂ)*w (some i))+
          L^2*K₀*(∑ i : Fin 3,(dir i:ℂ)*v (some i))+
          K₀*K₁*(∑ i : Fin 3,(dir i:ℂ)^2) := by
        simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold continuumWarpJet
        ring
      _ = _ := by rw [hc,mul_one]
  unfold continuumAngularJetPair continuumPhysicalRadialJetPair
  rw [hGrad,continuumWarpJet_radial_sum L K₀ dir w hdir,continuumWarpJet_radial_sum L K₁ dir v hdir]
  ring

theorem continuumWarpJet_radial_factor (L H r : ℂ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hL : L≠0) (hr : r≠0) (hdir : ∑ i : Fin 3,dir i^2=1) :
    let K := H*L*(v none+L*r*(∑ i : Fin 3,(dir i:ℂ)*v (some i)))
    let q := L*r
    let p := L*(1+H*r)
    (continuumWarpJet L K dir v none/r+∑ i : Fin 3,(dir i:ℂ)*continuumWarpJet L K dir v (some i)) =
      L*p*(v none/q+∑ i : Fin 3,(dir i:ℂ)*v (some i)) := by
  intro K q p
  rw [continuumWarpJet_radial_sum L K dir v hdir]
  unfold continuumWarpJet K q p
  field_simp
  ring

theorem continuumWarpJet_radial_pair (L H : ℂ) (r : ℝ) (dir : R3) (w v : Option (Fin 3)→ℂ)
    (hL : L≠0) (hr : r≠0) (hdir : ∑ i : Fin 3,dir i^2=1) (q : ℝ) (hq : (q:ℂ)=L*(r:ℂ)) :
    let K₀ := H*L*(w none+L*(r:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*w (some i)))
    let K₁ := H*L*(v none+L*(r:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*v (some i)))
    let p := L*(1+H*(r:ℂ))
    continuumRadialJetPair r dir (continuumWarpJet L K₀ dir w) (continuumWarpJet L K₁ dir v) =
      (L*p)^2*continuumRadialJetPair q dir w v := by
  intro K₀ K₁ p
  unfold continuumRadialJetPair
  rw [hq]
  rw [continuumWarpJet_radial_factor L H (r:ℂ) dir w hL (by exact_mod_cast hr) hdir,
    continuumWarpJet_radial_factor L H (r:ℂ) dir v hL (by exact_mod_cast hr) hdir]
  ring

end MolecularGround
