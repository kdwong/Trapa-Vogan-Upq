import Upq.SeparateFactors

/-! # Reduction of products of contractions on symmetric tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V}
    {E : Fin (d+1) → Module.End ℂ V} {u : ℝ}
namespace Contractions
variable (c : Contractions n J B E)
include c


theorem segment (i : Fin (d+1)) (l : List (Fin (d+1))) (hi : i ∉ l)
    (hl : l.length = d-i.val) (u : ℝ) {x : V} (hx : ∀ i j, i ≠ j → J i j x = x) :
    diagonal E u i (((u:ℂ)+d) • x - (l.map fun j ↦ E j x).sum) =
    ((u:ℂ)+i.val) • (((u:ℂ)+d) • x - ((i::l).map fun j ↦ E j x).sum) := by
  have he : E i (l.map fun j ↦ E j x).sum = ((d:ℂ)-i.val) • E i x := by
    rw [map_list_sum,List.map_map]
    have hh : (l.map (E i ∘ fun j ↦ E j x)) = l.map (fun _ ↦ E i x) := by
      apply List.map_congr_left
      intro j hj
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [Function.comp_apply,c.two i j hij,hx i j hij]
    rw [hh,List.map_const',List.sum_replicate,hl,← Nat.cast_smul_eq_nsmul ℂ,
      Nat.cast_sub (show i.val ≤ d by omega)]
  rw [diagonal,correction_apply,map_sub,map_smul,he,List.map_cons,List.sum_cons,
    Complex.ofReal_add,Complex.ofReal_natCast]
  module

end Contractions
end Fusion
end Upq.Hermitian
