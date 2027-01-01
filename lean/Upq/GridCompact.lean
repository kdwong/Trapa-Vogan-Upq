import Upq.GridRational

/-! # The two commuting compact factors and the source character -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

theorem first_rational (p q r s : ℕ) (t : Prop) :
    Rational (action (first (p := p) (q := q) r s t)) where
  bracket i j k l h h' f := by
    have he := DFunLike.congr_fun (bracket r s t i j k l h h') f
    rw [Derivation.commutator_apply,Derivation.sub_apply] at he
    split_ifs at he ⊢ <;> exact he
  finite := finite_polynomial _ (by
    rintro i j _ ⟨u,v⟩
    rw [first_X]
    split
    · exact ⟨1,(i,v),(one_smul _ _).symm⟩
    · exact ⟨0,(i,v),(zero_smul _ _).symm⟩)
  integral := integral_polynomial _ (by
    rintro i ⟨u,v⟩
    rw [first_X]
    split
    · next h => exact ⟨1,by rw [h.1,Int.cast_one,one_smul]⟩
    · exact ⟨0,by simp⟩)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
def dualAction (U : Action p q V) : Action p q V := fun i j ↦ -U j i

theorem dual_rational {U : Action p q V} (h : Rational U) : Rational (dualAction U) where
  bracket i j k l hij hkl x := by
    have he := h.bracket j i l k hij.symm hkl.symm x
    simp only [dualAction,LinearMap.neg_apply,map_neg,neg_neg]
    rw [he]
    split_ifs <;> abel
  finite x := by
    obtain ⟨W,hx,hw,hf⟩ := h.finite x
    exact ⟨W,hx,fun i j hij v hv ↦ W.neg_mem (hw j i hij.symm v hv),hf⟩
  integral x := by
    refine (span_mono ?_) (h.integral x)
    rintro v ⟨z,hz⟩
    exact ⟨fun i ↦ -z i,fun i ↦ by simp [dualAction,hz]⟩

def scalar (a b : ℤ) (i j : Index p q) : ℂ :=
  if i = j then (entry (vacuum p q a b) i : ℂ) else 0

def shift (a b : ℤ) (U : Action p q V) : Action p q V :=
  fun i j ↦ U i j + scalar a b i j • LinearMap.id

theorem shift_apply (a b : ℤ) (U : Action p q V) (i j : Index p q) (v : V) :
    shift a b U i j v = U i j v + scalar a b i j • v := rfl

theorem shifted_rational (a b : ℤ) {U : Action p q V} (h : Rational U) :
    Rational (shift a b U) where
  bracket i j k l hij hkl x := by
    simp only [shift_apply,map_add,map_smul,smul_add]
    rw [smul_comm (scalar a b i j) (scalar a b k l)]
    have he := h.bracket i j k l hij hkl x
    have hz : (if j = k then scalar a b i l • x else 0) =
        if i = l then scalar a b k j • x else 0 := by
      split_ifs <;> simp_all [scalar,eq_comm]
      rw [Shape.same_vacuum a b hkl]
    rw [show U i j (U k l x) = _ from sub_eq_iff_eq_add.mp he]
    split_ifs at hz ⊢ <;> abel_nf <;> grind
  finite x := by
    obtain ⟨W,hx,hw,hf⟩ := h.finite x
    exact ⟨W,hx,fun i j hij v hv ↦ W.add_mem (hw i j hij v hv) (W.smul_mem _ hv),hf⟩
  integral x := by
    refine (span_mono ?_) (h.integral x)
    rintro v ⟨z,hz⟩
    refine ⟨fun i ↦ z i + Sum.elim (fun _ ↦ a) (fun _ ↦ b) i,fun i ↦ ?_⟩
    rw [shift_apply,hz,Int.cast_add,add_smul]
    cases i <;> simp [scalar,vacuum]

end Upq.Oscillator.Grid
end
