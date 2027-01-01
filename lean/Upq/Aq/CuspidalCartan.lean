import Upq.Aq.CuspidalAxes
import Upq.Aq.SplitRoots
import Upq.Aq.RealAxes

/-! # The diagonal coordinates of the maximally split Cartan -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Vogan.Data
open Pf
variable {p q : ℕ} (D : Data p q)

def first (x : D.Axis) : D.Index := ⟨x.1,⟨x.2.val,by omega⟩⟩

def middle (x : D.Extra) : D.Index := ⟨x.val,⟨D.s x.val,by have := x.property; omega⟩⟩

theorem radial_first (x : D.Axis) : D.radial (D.first x) = D.split x / 2 := by
  have hx : (D.first x).2.val < min (D.r (D.first x).1) (D.s (D.first x).1) := x.2.isLt
  simp only [radial,dif_pos hx]
  rfl

theorem first_injective : Function.Injective D.first := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  obtain rfl : k = l := congrArg Sigma.fst h
  have e := congrArg (fun v : D.Index ↦ v.2.val) h
  exact congrArg (Sigma.mk k) (Fin.ext e)

theorem first_lt (x : D.Axis) : (D.first x).2 < (D.reflect (D.first x)).2 := by
  change (D.first x).2 < (D.first x).2.rev
  rw [Fin.lt_def,Fin.val_rev]
  simp only [first]
  omega

variable {D}

theorem Standard.fixed (h : D.Standard) (x : D.Extra) :
    D.reflect (D.middle x) = D.middle x := by
  have hx := x.property
  have hs := h.sizes x.val
  apply congrArg (Sigma.mk x.val)
  apply Fin.ext
  change (D.middle x).2.rev.val = (D.middle x).2.val
  rw [Fin.val_rev]
  simp only [middle]
  omega

private theorem reflected_twice (v : D.Index) : D.reflect (D.reflect v) = v :=
  congrArg (Sigma.mk v.1) (Fin.rev_rev v.2)

private theorem not_first (x : D.Axis) (y : D.Extra) : D.first x ≠ D.middle y := by
  intro he
  have hh := congrArg Sigma.fst he
  have ht := congrArg (fun v : D.Index ↦ v.2.val) he
  simp only [first,middle] at hh ht
  have hh' := x.2.isLt
  rw [← hh] at ht
  omega

private theorem not_last (x y : D.Axis) : D.first x ≠ D.reflect (D.first y) := by
  intro he
  have h₁ := (D.first_lt x)
  have h₂ := (D.first_lt y)
  change (D.first x).2 < (D.first x).2.rev at h₁
  rw [he] at h₁
  change (D.first y).2.rev < (D.first y).2.rev.rev at h₁
  rw [Fin.rev_rev] at h₁
  exact h₁.not_ge h₂.le

def position (e : Fin q ≃ D.Axis) (u : Fin (p-q) ≃ D.Extra) :
    AllSlots q (p-q) → D.Index
  | .inl (.inl i) => D.first (e i)
  | .inl (.inr i) => D.reflect (D.first (e i))
  | .inr i => D.middle (u i)

theorem Standard.coordinates (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k)
    (e : Fin q ≃ D.Axis) (u : Fin (p-q) ≃ D.Extra) :
    Function.Bijective (position e u) := by
  have he := D.first_injective.comp e.injective
  have hn (x : D.Axis) (y : D.Extra) : D.reflect (D.first x) ≠ D.middle y :=
    fun hh ↦ not_first x y (D.reflect.injective (hh.trans (h.fixed y).symm))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ((i|i)|i) ((j|j)|j) eq <;>
      simp only [position,Sum.inl.injEq,Sum.inr.injEq] at eq ⊢
    · exact he eq
    · exact (not_last _ _ eq).elim
    · exact (not_first _ _ eq).elim
    · exact (not_last _ _ eq.symm).elim
    · exact he (D.reflect.injective eq)
    · exact (hn _ _ eq).elim
    · exact (not_first _ _ eq.symm).elim
    · exact (hn _ _ eq.symm).elim
    · exact u.injective (Subtype.ext (congrArg Sigma.fst eq))
  have ht := (h.ranks hr).2
  simp only [AllSlots,Pos,Index,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,
    sum_add_distrib,Blocks.size_sum D.top D.r h.rows,Blocks.size_sum D.bottom D.s h.columns]
  omega

end Upq.Aq.Vogan.Data
end
