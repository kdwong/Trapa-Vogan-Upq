import Upq.GridVacuumTrace
import Upq.OscillatorKernelAdjoint

/-! # The two infinitesimal identities of the normalized oscillator kernel -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace Upq.Compact MvPolynomial Finset

namespace Joint.Polynomial
open Grid
variable {W : Joint D r s} (L : W.Polynomial a b)

def pullAction (Z : D.G.g) : Module.End ℂ (Grid.Poly D.p D.q r s) :=
  L.basis.symm.toLinearMap.comp ((W.ρ Z).comp L.basis.toLinearMap)

theorem derived (N : L.Noncompact) (h : (r:ℤ)-s = a-b) (Z : D.G.g) :
    Derived (L.pullAction Z) (directions D.G Z) (a+s) := by
  have hh : Rows (Grid.transpose.trans (Grid.transpose.trans L.basis))
      (D.G.units W.source) a b := by
    intro i j hij u
    simpa only [LinearEquiv.trans_apply,Grid.transpose_twice] using L.source_rows h i j hij u
  have he := action_columns hh N.source h
  intro f
  apply L.basis.injective
  rw [pullAction,LinearMap.comp_apply,LinearEquiv.coe_coe,L.basis.apply_symm_apply]
  conv_lhs => rw [LinearMap.comp_apply,LinearEquiv.coe_coe,generator_sum D.G Z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have hm := he i j (Grid.transpose f)
  rw [LinearEquiv.trans_apply,Grid.transpose_twice,LinearEquiv.trans_apply] at hm
  exact congrArg (fun u ↦ directions D.G Z i j • u) hm

set_option maxHeartbeats 550000 in
theorem derivative (N : L.Noncompact) (hd : (r:ℤ)-s = a-b) : Differentiates D L.ω W.ρ := by
  intro Z hZ u v g t
  obtain ⟨f,rfl⟩ := L.basis.surjective u
  obtain ⟨k,rfl⟩ := L.basis.surjective v
  let γ := fun z ↦ g * path D.G hZ z
  let B := fun z ↦ form (r := r) (s := s) a b (γ z)
  have ht := tangent_curve D.G hZ g t
  have hr := real_directions D.G hZ
  have hB : SmoothAt B t := diff_form hd ht
  have he := L.derived N hd Z
  have h0 : HasDerivAt (fun z ↦ B z 1 1) (B t (L.pullAction Z 1) 1) t := by
    have hv := vac_sum (γ t) hr hd
    rw [he]
    simp only [map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    unfold vac at hv
    unfold B
    rw [hv]
    simp_rw [vacuum_value _ _ _ hd]
    exact ht.correction hd
  have hv := hB.derived ht (fun z ↦ covariant a b (γ z)) (he.commutators (a+s) hr) h0 f k
  have hZf : W.ρ Z (L.basis f) = L.basis (L.pullAction Z f) := by
    rw [pullAction,LinearMap.comp_apply,LinearEquiv.coe_coe,L.basis.apply_symm_apply]; rfl
  rw [hZf]
  simp_rw [L.eval]
  exact hv

theorem infinitesimal (N : L.Noncompact) (hd : (r:ℤ)-s = a-b) : L.Infinitesimal :=
  ⟨L.derivative N hd,L.invariant N⟩

end Joint.Polynomial
end Upq.Oscillator
end
