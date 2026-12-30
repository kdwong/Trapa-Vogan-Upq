import Upq.FrontSplit

/-! # Placing prescribed signed pairs at the beginning -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}

theorem ordering (A : Order m) (B : Order n) (e : Fin g ⊕ Fin n ≃ Fin m)
    (he : ∀ j, A.row (e (.inr j)) = B.row j) :
    ∃ σ : Perm (Fin m), ∃ S : FrontSplit (A.reorder σ) B g, S.e = e := by
  have hc : g + n = m := by simpa using Fintype.card_congr e
  subst m
  let σ := finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin g)) B.σ).trans e)
  refine ⟨σ,⟨e,?_,?_,he⟩,rfl⟩
  · intro i
    change (σ.symm _).val = _
    simp [σ]
  · intro j
    change (σ.symm _).val = _
    simp [σ]

structure Arrangement (A : Order m) (B : Order n) (s t : Weight g) where
  σ : Perm (Fin m)
  S : FrontSplit (A.reorder σ) B g
  u : Weight m
  v : Weight m
  endpoints : A.Endpoints u v
  first_u : ∀ i, u (S.head i) = s i
  first_v : ∀ i, v (S.head i) = t i
  rest_u : ∀ j, u (S.old j) = B.upperEnd j
  rest_v : ∀ j, v (S.old j) = B.lowerEnd j

theorem arrange {s t : Weight g}
    (h : A.rows = (∑ i, ({pair (s i) (t i)} : Rows)) + B.rows) :
    Nonempty (Arrangement A B s t) := by
  let f := Sum.elim (fun i ↦ pair (s i) (t i)) B.row
  have he : univ.val.map f = univ.val.map A.row := by
    rw [← collected_rows,Fintype.sum_sum_type]
    exact (congrArg ((∑ i, ({pair (s i) (t i)} : Rows)) + ·) (collected_rows B.row)).trans h.symm
  obtain ⟨e,he⟩ := match_rows he
  obtain ⟨σ,S,rfl⟩ := ordering A B e (fun j ↦ he (.inr j))
  let u := (Sum.elim s B.upperEnd) ∘ S.e.symm
  let v := (Sum.elim t B.lowerEnd) ∘ S.e.symm
  refine ⟨σ,S,u,v,?_,by simp [u,FrontSplit.head],by simp [v,FrontSplit.head],
    by simp [u,FrontSplit.old],by simp [v,FrontSplit.old]⟩
  intro i
  obtain ⟨j,rfl⟩ := S.e.surjective i
  simp only [u,v,Function.comp_apply,symm_apply_apply,he]
  cases j with
  | inl i =>
    rcases le_total (s i) (t i) with h|h <;>
      simp [f,pair,h]
  | inr j => exact .inl ⟨rfl,rfl⟩

end Upq.Angular.Order
