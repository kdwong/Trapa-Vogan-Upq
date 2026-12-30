import Upq.BentEntries

/-! # The upper triangular factor on the inserted identity tensor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L)

def place (i : Fin n) : ℂ := ((A.σ.symm i).val:ℂ)
def bendCoeff (v : Weight n) (z : ℝ) (i : Fin n) := (z:ℂ)+v i+A.place i

theorem after_coeff (v : Weight n) (z : ℝ) (i : Fin n) :
    (((1-n-z : ℝ) : ℂ)-v i) + (#{s | A.earlier i s}:ℂ) = -A.bendCoeff v z i := by
  have hn := (A.σ.symm i).isLt
  rw [card_after,Nat.cast_sub (by omega : (A.σ.symm i).val ≤ n-1),
    Nat.cast_sub (by omega : 1 ≤ n)]
  unfold bendCoeff place
  push_cast
  ring

theorem bentTerm_cup (x : L.Bundle) (i k j s : Fin n) :
    bentTerm L (L.contragredient.cup x) i k j s =
    (if s = k then L.E k i (L.component j x) - (if i = j then L.component k x else 0)
      else 0) - if i = k then L.component j x else 0 := by
  unfold bentTerm
  rw [entry3_cup,entry3_cup,entry3_cup,if_pos rfl]
  by_cases h : s = k
  · subst s
    simp
  · simp [h]

theorem up_cup (v : Weight n) (z : ℝ) (x : L.Bundle) (i k j : Fin n) :
    L.entry3 i k j (A.up L.contragredient.contragredient v (1-n-z) (L.contragredient.cup x)) =
      (-A.bendCoeff v z i) • (if i = k then L.component j x else 0) -
        if A.earlier i k then
          L.E k i (L.component j x) - (if i = j then L.component k x else 0) else 0 := by
  rw [entry3_up,entry3_cup, sum_congr rfl (fun s _ ↦ bentTerm_cup L x i k j s),
    sum_sub_distrib,sum_ite_eq',sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ,← after_coeff,add_smul]
  simp only [mem_filter,mem_univ,true_and]
  abel

end Order
end Upq.Angular
