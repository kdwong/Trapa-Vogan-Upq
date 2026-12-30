import Upq.CyclicFactor
import Upq.CompactK
import Upq.DefiningRational

/-! # Contraction by a vector of lowering operators -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular.Space
variable {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
  (L : Space n) (D : Fin n → Module.End ℂ U)

def contraction : (L.V →ₗ[ℂ] U) →ₗ[ℂ] L.Bundle →ₗ[ℂ] U where
  toFun f := ∑ j, D j ∘ₗ f ∘ₗ L.component j
  map_add' f g := by simp [LinearMap.add_comp,LinearMap.comp_add,Finset.sum_add_distrib]
  map_smul' c f := by simp [LinearMap.smul_comp,LinearMap.comp_smul,Finset.smul_sum]

theorem contraction_sum (f : L.V →ₗ[ℂ] U) (p : L.Bundle) :
    L.contraction D f p = ∑ j, D j (f (L.component j p)) := by
  change (∑ j, D j ∘ₗ f ∘ₗ L.component j : L.Bundle →ₗ[ℂ] U) p = _
  simp only [LinearMap.sum_apply,comp_apply]

theorem contraction_single (f : L.V →ₗ[ℂ] U) (i) (u : L.V) :
    L.contraction D f (L.insertAt i u) = D i (f u) := by
  simp only [contraction_sum,insert_apply,apply_ite f,apply_ite (D _),map_zero,
    sum_ite_eq,mem_univ,if_true]

variable {L D} {f g : L.V →ₗ[ℂ] U}

theorem contraction_equiv (T : Module.End ℂ U) (i j : Fin n)
    (h : ∀ k u, T (D k (f u)) = (if j = k then D i (f u) else 0) + D k (f (L.E i j u)))
    (p : L.Bundle) : T (L.contraction D f p) = L.contraction D f (L.defining.E i j p) := by
  rw [contraction_sum,contraction_sum,map_sum]
  simp only [h,L.defining_apply,map_add,apply_ite f,apply_ite (D _),map_zero,
    sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  exact add_comm _ _

theorem contraction_move (T : Module.End ℂ U)
    (h : ∀ j u, T (D j (f u)) = D j (g u)) (p : L.Bundle) :
    T (L.contraction D f p) = L.contraction D g p := by
  rw [contraction_sum,contraction_sum,map_sum]
  exact sum_congr rfl fun _ _ ↦ h _ _

theorem contraction_raise (T : Module.End ℂ U) (i : Fin n) (c : ℤ)
    (h : ∀ j u, T (D j (f u)) = (if i = j then (c:ℂ) • f u else 0) - f (L.E j i u))
    (p : L.Bundle) : T (L.contraction D f p) = f (L.component i (L.K c p)) := by
  rw [contraction_sum,map_sum,K_apply,map_sub,map_smul,Order.casimir_apply]
  simp only [h,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,map_sub,map_smul,map_sum]

end Upq.Angular.Space
