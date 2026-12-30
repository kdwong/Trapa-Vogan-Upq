import Upq.MarkedFirst
import Upq.Portion

/-! # A common position for two consecutive angular weights -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {B C : Order (n+1)} {D : Rows}
variable {x y : Row} {i j k : Fin (n+1)} {r s b : ℤ}
namespace Order

def CutAt (A : Order n) (b : ℤ) (j : Fin (n+1)) :=
  ∀ i : Fin n, (j.succAbove i < j → b ≤ A.γ i) ∧ (j < j.succAbove i → A.γ i < b)

theorem cut_exists (ha : Antitone A.γ) (b : ℤ) : ∃ j, A.CutAt b j := by
  have h : Antitone (fun i ↦ ((2*A.γ i:ℤ):ℝ)) :=
    fun _ _ hi ↦ Int.cast_le.mpr (mul_le_mul_of_nonneg_left (ha hi) (by norm_num))
  obtain ⟨j,hj⟩ := insertion_point h ((2*b-1:ℤ):ℝ)
  refine ⟨j,fun i ↦ ⟨fun hi ↦ ?_,fun hi ↦ ?_⟩⟩
  · have e : 2*b-1 ≤ 2*A.γ i := Int.cast_le.mp ((hj i).1 hi)
    omega
  · have e : 2*A.γ i ≤ 2*b-1 := Int.cast_le.mp ((hj i).2 hi)
    omega

theorem CutAt.dominant (h : A.CutAt b j) (ha : Antitone A.γ)
    (hx : x.γ = b ∨ x.γ = b-1) (k : Fin (n+1)) :
    Antitone (A.adjoinAt x j k).γ := by
  intro p q hpq
  rcases j.eq_self_or_eq_succAbove p with ep|⟨p',ep⟩ <;>
    rcases j.eq_self_or_eq_succAbove q with eq|⟨q',eq⟩ <;> subst p <;> subst q
  · exact le_rfl
  · rw [γ,γ,adjoin_new,adjoin_old]
    have he := (h q').2 (lt_of_le_of_ne hpq (Fin.succAbove_ne _ _).symm)
    change A.γ q' ≤ x.γ
    omega
  · rw [γ,γ,adjoin_new,adjoin_old]
    have he := (h p').1 (lt_of_le_of_ne hpq (Fin.succAbove_ne _ _))
    change x.γ ≤ A.γ p'
    omega
  · rw [γ,γ,adjoin_old,adjoin_old]
    exact ha (Fin.succAbove_le_succAbove_iff.mp hpq)

end Order
end Upq.Angular
