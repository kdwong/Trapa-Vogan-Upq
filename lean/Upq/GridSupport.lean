import Upq.GridLengths

/-! # The four compact length bounds in every polynomial degree -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

open MvPolynomial Finset Grid

namespace Stage.Coordinates
variable {F : Stage S r s} {A : F.Actions} (C : Coordinates A a b)

theorem killed {f} {η : Dominant r s} (hx : C.basis f ∈ highest F.E.poly.E η)
    (i j : Index r s) (h : Precedes i j) (hne : i ≠ j) : col i j f = 0 := by
  have he := hx i j h
  rw [C.target_action i j (same_row h),if_neg hne,zero_smul,add_zero,if_neg hne,zero_smul] at he
  exact C.basis.injective (he.trans (map_zero C.basis).symm)

include C in
theorem fits (η : Dominant r s) (h : highest F.E.poly.E η ≠ ⊥) : Fits D.p D.q η.val := by
  obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨f,rfl⟩ := C.basis.surjective v
  have hf : f ≠ 0 := fun h ↦ hn (h ▸ map_zero _)
  have top := lengths (p := D.p) (q := D.q) (r := r) (s := s)
    Sum.inl Sum.inr Sum.inl Sum.inl_injective Sum.inr_injective (fun _ _ ↦ Sum.inl_ne_inr)
    Sum.inl_injective hf
  have bot := lengths (p := D.p) (q := D.q) (r := r) (s := s)
    Sum.inr Sum.inl Sum.inr Sum.inr_injective Sum.inl_injective (fun _ _ ↦ Sum.inr_ne_inl)
    Sum.inr_injective hf
  have ht : (∀ i, 0 < η.val.top i → i.val < D.p) ∧
      (∀ i, η.val.top i < 0 → r-D.q ≤ i.val) := by
    apply top _ η.val.top
    · intro m hm i
      have he := C.target_weight hv hm (.inl i)
      norm_num [vacuum,colWeight,Fintype.sum_sum_type,signedCount,sign,sum_neg_distrib,
        sub_eq_add_neg] at he
      exact he
    · intro i j hij
      have he := C.killed hv (.inl i) (.inl j) hij.le (Sum.inl_injective.ne hij.ne)
      norm_num [col,Fintype.sum_sum_type,sign,sum_neg_distrib,← sub_eq_add_neg] at he
      exact sub_eq_zero.mp he
  have hb : (∀ i, 0 < η.val.bottom i - ((D.q:ℝ)-D.p) → i.val < D.q) ∧
      (∀ i, η.val.bottom i - ((D.q:ℝ)-D.p) < 0 → s-D.p ≤ i.val) := by
    apply bot _ (fun i ↦ η.val.bottom i - ((D.q:ℝ)-D.p))
    · intro m hm i
      have he := C.target_weight hv hm (.inr i)
      norm_num [vacuum,colWeight,Fintype.sum_sum_type,signedCount,sign,sum_neg_distrib,
        sub_eq_add_neg] at he ⊢
      rw [add_comm (-(∑ _ : Fin D.p, _))] at he
      exact he
    · intro i j hij
      have he := C.killed hv (.inr i) (.inr j) hij.le (Sum.inr_injective.ne hij.ne)
      norm_num [col,Fintype.sum_sum_type,sign,sum_neg_distrib] at he
      rw [add_comm,← sub_eq_add_neg] at he
      exact sub_eq_zero.mp he
  exact ⟨ht.1,ht.2,fun i hi ↦ hb.1 i (sub_pos.mpr hi),fun i hi ↦ hb.2 i (sub_neg.mpr hi)⟩

end Stage.Coordinates
end Upq.Oscillator
end
