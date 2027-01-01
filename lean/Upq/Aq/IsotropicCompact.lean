import Upq.Aq.IsotropicEntries
import AlgebraicFPP.UnitaryGeneratorAdjoint

/-! # Compact generators and conjugation in isotropic coordinates -/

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

open UnitarySection UnitaryMatrixCoordinates

theorem theta_level (σ : Perm (Fin n)) (i : I) :
    level σ (theta i) = 2*(n:ℤ) - level σ i := by
  rcases i with (i|i)|i <;> simp only [theta,level] <;> omega

theorem theta_sq (i : I) : theta (theta i) = i := by rcases i with (i|i)|i <;> rfl

def scale : I → ℂ
  | .inl _ => 2⁻¹
  | .inr _ => 1

theorem scale_ne (i : I) : scale i ≠ 0 := by cases i <;> norm_num [scale]

theorem matrix_apply (i j : I) (u v : Fin (p+n)) :
    a.matrix i j u v = scale j * (a.vector i u * a.vector j v) := by
  cases j <;> simp [matrix,vecMulVec_apply,dual,scale,mul_left_comm]

theorem vector_conj (i : I) (u : Fin (p+n)) : star (a.vector i u) = a.vector i u := by
  rcases i with (i|i)|i <;> simp [vector,std,Pi.single_apply,apply_ite star]

theorem vector_theta (i : I) (u : Fin (p+n)) :
    a.vector (theta i) u = rowSign p n u * a.vector i u := by
  obtain ⟨u|u,rfl⟩ := (finSumFinEquiv : Index p n ≃ _).surjective u <;>
    rcases i with (i|i)|i <;>
      simp only [theta,vector,std,Pi.add_apply,Pi.sub_apply,Pi.single_apply,Equiv.apply_eq_iff_eq] <;>
        simp [rowSign,UnitarySection.row] <;> split <;> simp

theorem matrix_theta (i j : I) (u v : Fin (p+n)) :
    a.matrix (theta i) (theta j) u v = rowSign p n u * rowSign p n v * a.matrix i j u v := by
  have hs : scale (theta j) = scale j := by rcases j with (j|j)|j <;> rfl
  rw [matrix_apply,matrix_apply,hs,vector_theta,vector_theta]; ring

def compactRoot (i j : I) : G.g := a.root G i j + a.root G (theta i) (theta j)

theorem compactRoot_tangent (i j : I) : ∃ D, G.pair.inclusion D = a.compactRoot G i j := by
  suffices ∃ D, G.coords.lie (G.pair.inclusion D) = G.coords.lie (a.compactRoot G i j) by
    obtain ⟨D,hd⟩ := this
    exact ⟨D,G.coords.lie.injective hd⟩
  apply (G.coords.compactMatrixMap_range _).mpr
  intro u v huv
  rw [compactRoot,root,root,map_add,LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply,
    Matrix.add_apply,matrix_theta]
  cases hu : row p n u <;> cases hv : row p n v <;> simp [rowSign,hu,hv] at huv ⊢

theorem conjugate_root (i j : I) :
    scale i • G.context.conjugation.lie (a.root G i j) =
      -(scale j • a.root G (theta j) (theta i)) := by
  apply G.coords.lie.injective
  change G.coords.lie _ = G.coords.lie _
  rw [map_smul,G.coords.lieConjugation,map_neg,map_smul,root,root,
    LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply,BlockInductionCoordinates.signature_diagonal]
  ext u v
  rw [Matrix.smul_apply,Matrix.neg_apply,mul_diagonal,diagonal_mul,conjTranspose_apply,
    Matrix.neg_apply,Matrix.smul_apply,matrix_theta,matrix_apply,matrix_apply,
    star_mul,star_mul,vector_conj,vector_conj]
  have hs : star (scale j) = scale j := by cases j <;> simp [scale]
  rw [hs]
  simp only [smul_eq_mul,rowSign]
  ring

end Axial
end Upq.Aq.Pf.Isotropic
end
