import Upq.OrthogonalTypes
import Upq.DefiningRational

/-! # Tensoring a compact map with the identity of the defining representation -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L N : Space n} {γ : Weight n}

def tensorMap (L N : Space n) (f : L.V →ₗ[ℂ] N.V) : L.Bundle →ₗ[ℂ] N.Bundle :=
  N.assemble fun i ↦ f.comp (L.component i)

theorem tensor_component (f : L.V →ₗ[ℂ] N.V) (v : L.Bundle) (i : Fin n) :
    N.component i (L.tensorMap N f v) = f (L.component i v) := rfl

theorem tensor_equiv (f : L.V →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.E i j v)) (i j : Fin n) (v : L.Bundle) :
    N.defining.E i j (L.tensorMap N f v) = L.tensorMap N f (L.defining.E i j v) := by
  apply N.bundle_ext
  intro a
  rw [N.defining_apply,tensor_component,tensor_component,hf,tensor_component,L.defining_apply,
    map_add,apply_ite f,map_zero]

theorem tensor_polynomial (f : L.V →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.E i j v)) (A : Order n) (z : ℝ) (v : L.Bundle) :
    A.P N z (L.tensorMap N f v) = L.tensorMap N f (A.P L z v) := by
  have ht : A.T N z (L.tensorMap N f v) = L.tensorMap N f (A.T L z v) := by
    apply N.bundle_ext
    intro i
    simp only [Order.T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,
      map_smul,Order.above_apply,tensor_component,hf,map_add,map_sum,apply_ite f,map_zero]
  rw [Order.P,Order.P,Module.End.mul_apply,Module.End.mul_apply,ht]
  apply N.bundle_ext
  intro i
  simp only [Order.U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,
    map_smul,Order.below_apply,tensor_component,hf,map_add,map_sum,apply_ite f,map_zero]

def Embedding.tensor (e : L.Embedding N) : L.defining.Embedding N.defining where
  f := L.tensorMap N e.f
  isometry x y := by
    rw [N.bundle_inner,L.bundle_inner x y]
    exact sum_congr rfl fun i _ ↦ e.isometry _ _
  equiv := tensor_equiv e.f e.equiv

end Upq.Angular.Space
