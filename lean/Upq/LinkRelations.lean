import Upq.TensorLink

/-! # Relations for two contractions with the same dual position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem link_square (i : Fin d) (v : (L.carried d).V) :
    L.link i (L.link i v) = (n:ℂ) • L.link i v := by
  apply L.contragredient.entries_ext
  intro a
  rw [map_smul,link_entry,link_entry]
  have he (k : Fin n) : L.component k
      (L.contragredient.entry (Function.update a i k) (L.link i v)) =
      ∑ j, L.component j (L.contragredient.entry (Function.update a i j) v) := by
    rw [link_entry,Function.update_self,insert_apply,if_pos rfl]
    simp only [Function.update_idem]
  rw [← map_smul]
  simp only [he,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem link_twice (i j : Fin d) (hij : i ≠ j) (v : (L.carried d).V) :
    L.link i (L.link j v) = L.link i (L.contragredient.shuffle (swap i j) v) := by
  apply L.contragredient.entries_ext
  intro a
  rw [link_entry,link_entry]
  apply congrArg (L.insertAt (a i))
  rw [sum_eq_single (a j)]
  · rw [link_entry,Function.update_of_ne hij.symm,insert_apply,if_pos rfl]
    apply sum_congr rfl
    intro k _
    have he : Function.update (Function.update a i (a j)) j k =
        (Function.update a i k) ∘ swap i j := by
      funext s
      by_cases hi : s = i
      · subst s
        simp [hij,hij.symm]
      by_cases hj : s = j
      · subst s
        simp
      simp [hi,hj,swap_apply_of_ne_of_ne hi hj]
    rw [entry_shuffle,he]
  · intro k _ hk
    rw [link_entry,Function.update_of_ne hij.symm,insert_apply,if_neg hk.symm]
  · simp

end Space
end Upq.Angular
