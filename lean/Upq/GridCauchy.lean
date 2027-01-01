import Upq.GridJointLine
import Upq.GridExistence

/-! # The compact Cauchy decomposition in the first polynomial degree -/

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

theorem initial_eq (η : Dominant r s) :
    F.E.poly.initial η = (Grid.lowest D.p D.q η).map C.basis.toLinearMap := by
  ext x
  obtain ⟨f,rfl⟩ := C.basis.surjective x
  have h : C.basis f ∈ highest F.E.poly.E η ↔ Grid.Upper η f := by
    change (∀ i j, Precedes i j → F.E.poly.E i j (C.basis f) =
      (if i = j then (entry η.val i : ℂ) else 0) • C.basis f) ↔ _
    unfold Upper
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hij
    rw [C.target_action i j (same_row hij),← map_smul,C.basis.injective.eq_iff]
    by_cases e : i = j
    · rw [if_pos e,if_pos e,if_pos e,offset,Complex.ofReal_sub,sub_smul,
        eq_sub_iff_add_eq]
    · simp [e]
  rw [PolynomialSpace.initial,Submodule.mem_inf,C.grade,h,Submodule.mem_map]
  constructor
  · exact fun he ↦ ⟨f,(lowest_iff _ _).mpr he,rfl⟩
  · rintro ⟨g,hg,he⟩
    rw [← C.basis.injective he]
    exact (lowest_iff _ _).mp hg

include C in
theorem cauchy (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s) (hd : (r:ℤ)-s = a-b)
    (Q : Shape D.p D.q) : A.Cauchy a b Q := by
  unfold Actions.Cauchy
  rw [C.initial_eq]
  refine (joint_weights hr hs a b Q (lowest_ne_bot Q.fits)).diagonal D.G
    (shifted_rational _ _ (first_rational _ _ _ _ True))
    (dual_rational (first_rational _ _ _ _ False)) (joint _ _ _ _ _ _)
    (plus_stable _ _ _ _ _) (minus_stable _ _ _) C.basis ?_
  intro i j hij f
  rw [C.source_action hd i j hij,plus_apply,minus_apply,row_decomposition _ _ hij]
  apply congrArg C.basis
  rw [sub_eq_add_neg,add_right_comm]
  rfl

end Stage.Coordinates
end Upq.Oscillator
end
