import Upq.SeparatedRows

/-! # Highest weights for a change across the marked row -/

noncomputable section
namespace Upq.Angular.Sides
variable {n a b : ℕ} {A : Order n} {x : Row} {S : Sides n a b}
  {i : Fin a} {k : Fin b} {m : Fin (n+1)}

def old (S : Sides n a b) (A : Order n) (i : Fin a) (k : Fin b) : Weight n :=
  A.γ + box (S.left i) - box (S.right k)

def raised (S : Sides n a b) (A : Order n) (x : Row) (m : Fin (n+1))
    (i : Fin a) (k : Fin b) : Weight (n+1) :=
  (A.adjoinAt x S.mark m).γ + box (S.l i) - box (S.r k)

@[simp] theorem old_left (u : Fin a) :
    S.old A i k (S.left u) = -((S.L A).γ - box i) u := by
  simp [old,box,(S.left_right u k).ne,S.left_anti.injective.eq_iff]
  omega

@[simp] theorem old_right (v : Fin b) :
    S.old A i k (S.right v) = ((S.R A).γ - box k) v := by
  simp [old,box,(S.left_right i v).ne',S.right_mono.injective.eq_iff]

@[simp] theorem raised_old (u : Fin n) :
    S.raised A x m i k (S.mark.succAbove u) = S.old A i k u := by
  simp [raised,old,l,r,Order.γ,box,Fin.succAbove_right_injective.eq_iff]

@[simp] theorem raised_mark : S.raised A x m i k S.mark = x.γ := by
  simp [raised,Order.γ,box,(S.l_lt i).ne',(S.lt_r k).ne]

theorem left_sub (h : Antitone (S.old A i k)) : Subtract (S.L A).γ ((S.L A).γ - box i) := by
  refine ⟨fun u v huv ↦ ?_,i,rfl⟩
  have e := h (S.left_anti.antitone huv)
  rwa [old_left,old_left,neg_le_neg_iff] at e

theorem right_sub (h : Antitone (S.old A i k)) : Subtract (S.R A).γ ((S.R A).γ - box k) := by
  refine ⟨fun u v huv ↦ ?_,k,rfl⟩
  have e := h (S.right_mono.monotone huv)
  rwa [old_right,old_right] at e

theorem first (hc : A.CutAt x.γ S.mark) (h : Antitone (S.old A i k)) (m : Fin (n+1)) :
    First (A.adjoinAt x S.mark m).γ (S.raised A x m i k) := by
  refine ⟨?_,S.l i,S.r k,S.lr i k,rfl⟩
  intro p q hpq
  rcases S.mark.eq_self_or_eq_succAbove p with ep|⟨p',ep⟩ <;>
    rcases S.mark.eq_self_or_eq_succAbove q with eq|⟨q',eq⟩ <;> subst p <;> subst q
  · exact le_rfl
  · rw [raised_mark,raised_old]
    rcases S.cases q' with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact False.elim ((S.l_lt u).not_ge hpq)
    · have e := right_angle hc v
      rw [old_right,Pi.sub_apply,Rγ]
      unfold box
      split <;> omega
  · rw [raised_mark,raised_old]
    rcases S.cases p' with ⟨u,rfl⟩|⟨v,rfl⟩
    · have e := left_angle hc u
      rw [old_left,Pi.sub_apply,Lγ]
      unfold box
      split <;> omega
    · exact False.elim ((S.lt_r v).not_ge hpq)
  · rw [raised_old,raised_old]
    exact h (Fin.succAbove_le_succAbove_iff.mp hpq)

end Upq.Angular.Sides
