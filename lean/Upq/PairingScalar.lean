import Upq.InvariantPair
import Mathlib.Tactic.LinearCombination

/-! # Uniqueness of the invariant pairing on a cyclic standard module -/

noncomputable section
open ClassicalFPP
open scoped ComplexConjugate
namespace Upq.UnitaryPair
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {μ : Dominant p n} (Y : G.SimpleQuotient T)
  (hc : T.IsHarishChandra) (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y μ)
  (hl : Module.finrank ℂ (G.hw T μ) = 1)
  (H : G.Form Y.Y) (hn : H.toForm ≠ 0)

include hc hs hl hn

theorem SimpleQuotient.real_scalar (J : G.Form T) :
    ∃ r : ℝ, ∀ x y, J.toForm x y = (r : ℂ) * H.toForm (Y.map x) (Y.map y) := by
  obtain ⟨K,he⟩ := Y.descend J (Y.kernel_in_radical hc J hs hl)
  by_cases h0 : K.toForm = 0
  · exact ⟨0,fun x y ↦ by rw [← he,h0]; simp⟩
  obtain ⟨r,_,hr⟩ := Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
    G.points G.separate G.real H K G.continuous Y.simple (Y.Y.admissible Y.hc) hn h0
  refine ⟨r,fun x y ↦ ?_⟩
  rw [← he,hr]
  rfl

theorem SimpleQuotient.scalar {B : Sesqui T.V} (hb : G.Invariant T B) :
    ∃ c : ℂ, ∀ x y, B x y = c * H.toForm (Y.map x) (Y.map y) := by
  obtain ⟨a,ha⟩ := Y.real_scalar hc hs hl H hn (hb.part 1)
  obtain ⟨b,hb'⟩ := Y.real_scalar hc hs hl H hn (hb.part Complex.I)
  refine ⟨((a : ℂ) - Complex.I*b)/2,fun x y ↦ ?_⟩
  have e := ha x y
  have f := hb' x y
  simp only [Invariant.part_apply,map_one,one_mul,Complex.conj_I,neg_mul] at e f
  have g := congrArg (Complex.I * ·) f
  simp only [mul_add,mul_neg,← mul_assoc,Complex.I_mul_I,neg_mul,one_mul] at g
  linear_combination (e - g) / 2

end Upq.UnitaryPair
