import Upq.Aq.IsotropicBasis

/-! # Ordering the isotropic lines and the unpaired axes -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace Axial
variable (a : Axial p q h) (σ : Perm (Fin q))

include a in
theorem count : q+h = p := by
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr a

/-- In the standard lower triangular order the negative lines occur
first, then the residual block, then the positive lines in reverse. -/
def place : AllSlots q h → Fin (p+q)
  | .inl (.inl i) => ⟨p+q-1-(σ.symm i).val,by omega⟩
  | .inl (.inr i) => ⟨(σ.symm i).val,by omega⟩
  | .inr i => ⟨q+i.val,by have := a.count; omega⟩

theorem place_injective : Function.Injective (a.place σ) := by
  have := a.count
  rintro ((i|i)|i) ((j|j)|j) e
  all_goals
    have h := congrArg Fin.val e
    simp only [place] at h
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
    first | omega | (apply σ.symm.injective; apply Fin.ext; omega)

def order : AllSlots q h ≃ Fin (p+q) :=
  Equiv.ofBijective (a.place σ) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨a.place_injective σ,by rw [a.card,Fintype.card_fin]⟩)

theorem lower {i j : AllSlots q h} (hlt : a.order σ j < a.order σ i) :
    level σ i < level σ j ∨
      ∃ k l : Fin h, i = rest k ∧ j = rest l ∧ l < k := by
  have := a.count
  change a.place σ j < a.place σ i at hlt
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp only [place,Fin.mk_lt_mk] at hlt
  all_goals first | (left; simp only [level]; omega) | exact Or.inr ⟨i,j,rfl,rfl,by omega⟩

end Axial
end Upq.Aq.Pf.Isotropic

end
