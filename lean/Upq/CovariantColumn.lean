import AlgebraicFPP.SpectralMatrixCovariance
import Upq.UnitBrackets

/-! # A matrix of operators acting on the dual defining factor -/

noncomputable section
open LinearMap Finset ClassicalFPP.SpectralPolynomial.MatrixUnit
namespace Upq
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

abbrev Entry (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Fin n → Fin n → Module.End ℂ V

abbrev Column (n : ℕ) (W V : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] := Fin n → W →ₗ[ℂ] V

namespace Column

def act (M : Entry n V) (s : ℂ) (S : Column n W V) : Column n W V :=
  fun i ↦ s • S i + ∑ j, M i j ∘ₗ S j

theorem act_apply (M : Entry n V) (s : ℂ) (S : Column n W V) (i : Fin n) (v : W) :
    act M s S i v = s • S i v + ∑ j, M i j (S j v) := by
  simp only [act,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,comp_apply]

def Equivariant (E : Entry n V) (L : Entry n W) (S : Column n W V) :=
  ∀ a b i v, E a b (S i v) = S i (L a b v) + if b = i then S a v else 0

variable {E M : Entry n V} {L : Entry n W} {S : Column n W V}

theorem transform_entry (hM : Covariant E M) (hS : Equivariant E L S)
    (a b i j : Fin n) (v : W) :
    E a b (M i j (S j v)) = M i j (S j (L a b v)) +
      (if b = i then M a j (S j v) else 0) +
      (if b = j then M i j (S a v) else 0) - (if a = j then M i b (S j v) else 0) := by
  rw [commutator_eq (hM a b i j),hS,map_add,LinearMap.sub_apply]
  split_ifs <;> (try simp only [map_zero,LinearMap.zero_apply]) <;> abel

theorem transform (hM : Covariant E M) (hS : Equivariant E L S) (s : ℂ) :
    Equivariant E L (act M s S) := by
  intro a b i v
  simp only [act_apply,map_add,map_smul,map_sum,transform_entry hM hS,hS a b i v,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  by_cases h : b = i <;> simp only [h,if_true,if_false,smul_add,smul_zero,sum_const_zero] <;> abel

end Column
end Upq
