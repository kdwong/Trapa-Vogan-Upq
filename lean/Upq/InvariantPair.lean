import Upq.ConnectedForm
import Upq.DescendedForm

/-! # The two Hermitian parts of the pairing with the opposite standard module -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
open scoped ComplexConjugate
namespace Upq
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Sesqui.opposite (B : Sesqui V) : Sesqui V :=
  B.flip.compr₂ₛₗ (starLinearEquiv ℂ).toLinearMap

namespace UnitaryPair
variable {p n : ℕ} (G : UnitaryPair p n) (T : Representations.{0} G.pair)

/-- Invariance is imposed before symmetry has been proved. -/
structure Invariant (B : Sesqui T.V) : Prop where
  lie : ∀ Z x y, B (T.action Z x) y =
    B x (-(T.action (G.context.conjugation.lie Z) y))
  compact : ∀ k x y, B (atPoint (G.context.conjugation.coordinate.point k).ofConv T.coaction x)
    (atPoint k.ofConv T.coaction y) = B x y

variable {G T} {B : Sesqui T.V} (h : G.Invariant T B)

include h

def Invariant.part (c : ℂ) : G.Form T := by
  refine (Aq.CompactProduct.connectedPair G).form G.context.conjugation T
    (c • B + conj c • B.opposite) ?_ ?_
  · constructor
    intro x y
    change conj (c * B x y + conj c * conj (B y x)) =
      c * B y x + conj c * conj (B x y)
    simp [add_comm]
  · intro Z x y
    let z := G.context.conjugation.lie Z
    have he := h.lie z y x
    rw [show G.context.conjugation.lie z = Z from G.context.conjugation.involutive Z,
      map_neg] at he
    change c * B (T.action Z x) y + conj c * conj (B y (T.action Z x)) =
      c * B x (-(T.action z y)) + conj c * conj (B (-(T.action z y)) x)
    rw [h.lie Z,map_neg B,LinearMap.neg_apply,he,neg_neg]

theorem Invariant.part_apply (c : ℂ) (x y : T.V) :
    (h.part c).toForm x y = c * B x y + conj c * conj (B y x) := rfl

end UnitaryPair
end Upq
