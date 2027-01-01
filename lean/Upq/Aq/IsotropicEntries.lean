import Upq.Aq.LanglandsChamber

/-! # Coordinates for the trace of the isotropic parabolic -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

namespace Axial
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (a : Axial p n h) (G : UnitaryPair p n)
local notation "I" => AllSlots n h

def entries : G.g →ₗ[ℂ] Matrix I I ℂ :=
  (LinearMap.toMatrix a.basis a.basis).toLinearMap.comp
    (Matrix.toLin'.toLinearMap.comp G.coords.lie.toLieHom.toLinearMap)

theorem entries_root (i j : I) :
    a.entries G (a.root G i j) = single i j 1 := by
  ext k l
  change LinearMap.toMatrix a.basis a.basis
    (Matrix.toLin' (G.coords.lie (a.root G i j))) k l = _
  rw [LinearMap.toMatrix_apply,Matrix.toLin'_apply,root,LieEquiv.apply_symm_apply,
    basis_apply,matrix,vecMulVec_mulVec,dual_vector,← basis_apply]
  by_cases hl : j = l
  · subst l
    simp [single_apply,Finsupp.single_apply]
  simp [hl]

theorem expansion (Z : G.g) :
    Z = ∑ i, ∑ j, a.entries G Z i j • a.root G i j := by
  have hi : Function.Injective (a.entries G) :=
    (LinearMap.toMatrix a.basis a.basis).injective.comp
      (Matrix.toLin'.injective.comp G.coords.lie.injective)
  apply hi
  rw [map_sum]
  simp only [map_sum,map_smul,entries_root,smul_single,smul_eq_mul,mul_one]
  exact Matrix.matrix_eq_sum_single _

theorem entries_lie (Y Z : G.g) :
    a.entries G ⁅Y,Z⁆ = a.entries G Y * a.entries G Z - a.entries G Z * a.entries G Y := by
  change LinearMap.toMatrix a.basis a.basis (Matrix.toLin' (G.coords.lie ⁅Y,Z⁆)) = _
  rw [G.coords.lie.map_lie,LieRing.of_associative_ring_bracket,map_sub,map_sub,
    Matrix.toLin'_mul,Matrix.toLin'_mul,LinearMap.toMatrix_comp a.basis a.basis a.basis,LinearMap.toMatrix_comp a.basis a.basis a.basis]
  rfl

end Axial
end Upq.Aq.Pf.Isotropic
end
