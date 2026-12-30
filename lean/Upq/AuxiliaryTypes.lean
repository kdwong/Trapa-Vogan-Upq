import Upq.AuxiliaryTensorMap

/-! # Orthogonal expansion of a polynomial form over simple compact modules -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L N : Space n} {γ : Weight n}
namespace Decomposition
variable (U : N.Decomposition)

def joinAux (v : ∀ i, (U.L i).Bundle) : N.Bundle := ∑ i, (U.emb i).tensor.f (v i)

theorem component_joinAux (v : ∀ i, (U.L i).Bundle) (j : Fin n) :
    N.component j (U.joinAux v) = U.join (fun i ↦ (U.L i).component j (v i)) := by
  rw [joinAux,map_sum,join]
  rfl

theorem pair_aux (v w : ∀ i, (U.L i).Bundle) :
    ⟪U.joinAux v,U.joinAux w⟫_ℂ = ∑ i, ⟪v i,w i⟫_ℂ := by
  rw [N.bundle_inner]
  simp only [component_joinAux,pair_join]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ (bundle_inner _ _ _).symm

theorem expand_aux {x : N.Bundle} (hx : x ∈ N.defining.weight γ) :
    ∃ v : ∀ i, (U.L i).Bundle, (∀ i, v i ∈ (U.L i).defining.weight γ) ∧ x = U.joinAux v := by
  choose w hw he using fun j ↦ U.expand ((N.defining_weight _ _).mp hx j)
  let v : ∀ i, (U.L i).Bundle := fun i ↦ WithLp.toLp 2 (fun j ↦ w j i)
  refine ⟨v,fun i ↦ ((U.L i).defining_weight _ _).mpr (fun j ↦ hw j i),?_⟩
  apply N.bundle_ext
  intro j
  rw [U.component_joinAux]
  exact he j

theorem P_pair (hN : N.Rational) (A : Order n) (z : ℝ) (v w : ∀ i, (U.L i).Bundle) :
    ⟪A.H N.defining (A.P N z (U.joinAux v)),U.joinAux w⟫_ℂ =
      ∑ i, ⟪A.H (U.L i).defining (A.P (U.L i) z (v i)),w i⟫_ℂ := by
  rw [← U.pair_aux (fun i ↦ A.H (U.L i).defining (A.P (U.L i) z (v i))) w]
  congr 1
  rw [joinAux,map_sum,map_sum,joinAux]
  apply sum_congr rfl
  intro i _
  have he : A.P N z ((U.emb i).tensor.f (v i)) =
      (U.emb i).tensor.f (A.P (U.L i) z (v i)) :=
    tensor_polynomial _ (U.emb i).equiv _ _ _
  rw [he,(U.emb i).tensor.opposition (U.simple i).rational.defining hN.defining]

end Decomposition
end Upq.Angular.Space

namespace Upq.Angular
theorem Order.poly_of_simple {n : ℕ} {A : Order n} {z : ℝ} {N : Space n} (hn : N.Rational)
    (h : ∀ (L : Space n) δ, L.Simple δ → A.PolyNonnegative L z) : A.PolyNonnegative N z := by
  obtain ⟨U⟩ := Space.External.complete hn
  intro x hx
  obtain ⟨v,hv,rfl⟩ := U.expand_aux hx
  rw [U.P_pair hn,Complex.re_sum]
  exact sum_nonneg fun i _ ↦ h _ _ (U.simple i) _ (hv i)

end Upq.Angular
