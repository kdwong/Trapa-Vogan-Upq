import Upq.TriangleInverse
import Upq.OppositionAdjoint

/-! # Lemma 7.1 away from the endpoints -/

noncomputable section
namespace Upq
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem preimage_stable {B : Module.End ℂ V} (hb : Function.Injective B)
    (U : Submodule ℂ V) (hu : ∀ v ∈ U, B v ∈ U) {x : V} (hx : B x ∈ U) : x ∈ U := by
  let T : Module.End ℂ U := B.restrict hu
  have ht : Function.Injective T := fun _ _ he ↦ Subtype.ext (hb (congrArg Subtype.val he))
  obtain ⟨u,he⟩ := LinearMap.surjective_of_injective ht ⟨B x,hx⟩
  exact hb (show B u.val = B x from congrArg Subtype.val he) ▸ u.property

namespace Angular.Order
variable {n : ℕ} {A : Order n} {R : Rows} {L : Space n} {z : ℝ}

theorem regular_off (ha : A.Presents R) (hl : L.Rational)
    (hu : ∀ i, z ≠ ((A.row i).u : ℝ)) (hv : ∀ i, z ≠ ((A.row i).v : ℝ)) :
    A.Regular L z := by
  let N := L.defining.weight A.γ ⊓ LinearMap.ker (A.H L.defining)
  have hN : ∀ x ∈ N, A.P L z x ∈ N := by
    intro x hx
    exact ⟨A.P_weight hl z hx.1,polynomial_radical ha hl hx.1 hx.2 z⟩
  intro x hx he
  exact (preimage_stable (P_injective L hu hv) N hN (x := x) ⟨A.P_weight hl z hx,he⟩).2

theorem endpoint_of_singular (ha : A.Presents R) (hl : L.Rational) (h : ¬ A.Regular L z) :
    ∃ r ∈ R, z = (r.u : ℝ) ∨ z = (r.v : ℝ) := by
  by_contra! hn
  have hm (i) : A.row i ∈ R := by rw [← ha.1]; exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact h (regular_off ha hl (fun i ↦ (hn _ (hm i)).1) (fun i ↦ (hn _ (hm i)).2))

end Angular.Order
end Upq
