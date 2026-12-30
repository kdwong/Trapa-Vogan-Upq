import Upq.Bend

/-! # Entries of a triangular factor with two contragredient positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L)

def bentTerm (y : L.tripleDual.V) (i k j s : Fin n) : L.V :=
  L.E s i (L.entry3 s k j y) - (if i = j then L.entry3 s k s y else 0) -
    (if i = k then L.entry3 s s j y else 0)

theorem entry3_aux (y : L.tripleDual.V) (i k j s : Fin n) :
    L.component j (L.contragredient.component k
      (L.contragredient.contragredient.E s i (L.contragredient.contragredient.component s y))) =
    bentTerm L y i k j s := by
  rw [contragredient_apply,map_sub,contragredient_apply,apply_ite (L.component j),map_zero]
  rfl

theorem entry3_up (v : Weight n) (t : ℝ) (y : L.tripleDual.V) (i k j : Fin n) :
    L.entry3 i k j (A.up L.contragredient.contragredient v t y) =
    ((t:ℂ)-v i) • L.entry3 i k j y - ∑ s with A.earlier i s, bentTerm L y i k j s := by
  rw [entry3_apply,up_apply,← sum_filter,map_sub,map_smul,map_sum,map_sub,map_smul,map_sum]
  congr 1
  exact sum_congr rfl fun s _ ↦ entry3_aux L y i k j s

theorem entry3_down (u : Weight n) (t : ℝ) (y : L.tripleDual.V) (i k j : Fin n) :
    L.entry3 i k j (A.down L.contragredient.contragredient u t y) =
    ((t:ℂ)-u i) • L.entry3 i k j y - ∑ s with A.earlier s i, bentTerm L y i k j s := by
  rw [entry3_apply,down_apply,← sum_filter,map_sub,map_smul,map_sum,map_sub,map_smul,map_sum]
  congr 1
  exact sum_congr rfl fun s _ ↦ entry3_aux L y i k j s

theorem card_after (i : Fin n) : #{s | A.earlier i s} = n-1-(A.σ.symm i).val := by
  have he : (univ.filter fun j ↦ A.earlier i j) = (Ioi (A.σ.symm i)).map A.σ.toEmbedding := by
    ext j
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ j),Finset.mem_map_equiv,Finset.mem_Ioi]
    rfl
  rw [he,card_map,Fin.card_Ioi]

end Order
end Upq.Angular
