import Upq.Aq.LeviAlternation

/-! # Independence of the order used in the regular Weyl numerator -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α β : Type} [Fintype α] [Fintype β] {c x r : α → ℤ}
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

theorem chamber.shift (hr : chamber c r r) (hx : chamber c r x) :
    chamberShift c r = chamberShift c x := by
  funext i
  unfold chamberShift
  congr 2
  ext j
  simp only [mem_filter,mem_univ,true_and]
  by_cases he : c j = c i
  · have h : r j < r i ↔ x j < x i := by
      refine ⟨hx.2 j i he,fun ht ↦ ?_⟩
      by_contra! h
      rcases h.eq_or_lt with h|h
      · exact ht.ne (congrArg x (hr.1 (Prod.ext he h.symm)))
      exact ht.asymm (hx.2 i j he.symm h)
    rw [h]
  simp [he]

theorem chamber.shift_regular (hr : chamber c r r) :
    Function.Injective (chamberShift c r) := by
  obtain ⟨τ,_,h⟩ := arrange (Fintype.equivFin α) hr
  intro a b he
  obtain ⟨i,rfl⟩ := τ.surjective a
  obtain ⟨j,rfl⟩ := τ.surjective b
  rw [h,h] at he
  exact congrArg τ (Fin.ext (by omega))

theorem shift_rename (π : β ≃ α) :
    chamberShift (c ∘ π) (r ∘ π) = chamberShift c r ∘ π := by
  funext i
  simp only [Function.comp_apply,chamberShift]
  congr 1
  exact Finset.card_equiv π (by intro a; simp)

variable [DecidableEq α] [DecidableEq β]

theorem denominator_ne_zero (hr : chamber c r r) :
    numerator c (chamberShift c r) ≠ 0 := by
  let d := chamberShift c r
  have h : (numerator c d).coeff d = 1 := by
    rw [numerator,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Fintype.sum_eq_single 1]
    · simp
    intro σ hσ
    have hn : d ∘ σ ≠ d := fun he ↦ hσ (Equiv.ext fun a ↦ hr.shift_regular (congrFun he a))
    split <;> simp [Ne.symm hn]
  intro he
  rw [show numerator c d = 0 from he] at h
  simp at h

theorem inducing_eq_of_shifted (hr : chamber c r r)
    (P : Parabolic G I) (e : α ≃ Fin (p+q)) (X Y : Representations.{0} P.pair)
    (h : shiftedCharacter P e c r X = shiftedCharacter P e c r Y) :
    inducing P e X = inducing P e Y :=
  mul_right_cancel₀ (denominator_ne_zero hr) h

theorem reindex_shifted (P : Parabolic G I) (e : α ≃ Fin (p+q))
    (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V)
    (π : β ≃ α) (h : shiftedCharacter P e c r Z = numerator c x) :
    shiftedCharacter P (π.trans e) (c ∘ π) (r ∘ π) Z = numerator (c ∘ π) (x ∘ π) := by
  have hπ := congrArg (rename π) h
  rw [shiftedCharacter,map_mul,rename_inducing P e π Z hz,numerator_reindex,numerator_reindex] at hπ
  rwa [shiftedCharacter,shift_rename]

end Upq.Aq.Pf.WeylTensor
end
