import Upq.Aq.NestedDeterminant
import ClassicalFPP.RightDerivedShortExact

/-! # Isomorphisms of inducing modules on a fixed Levi block -/

noncomputable section
open ClassicalFPP CategoryTheory
open Representations
namespace Upq.Aq
variable {p q r s : ℕ} {I J : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}

theorem Parabolic.induction_isZero (P : Parabolic H J) (j : ℕ)
    {Z : Representations.{0} P.pair} (hz : Limits.IsZero Z) :
    Limits.IsZero ((P.N.rightInductionFunctor H.algebraic.preservesBracket j).obj Z) := by
  let := HasDerivedCategory.standard (Representations.{0} P.N.ambientPair)
  let := HasDerivedCategory.standard (Representations.{0} H.pair)
  let := Representations.enoughInjectives P.N.ambient_bracket
  unfold SectionFour.RelativeNormalizedInductionData.rightInductionFunctor Representations.zuckermanDerived
  rw [Functor.comp_obj]
  exact Functor.map_isZero _ (P.N.normalizedCoinductionFunctor.map_isZero hz)

namespace Nest.Within
variable {Q : Parabolic H J} {k : Fin J.length} {u : Within Q.layout k p q}
  {X Y : Representations.{0} G.pair} {V W : Representations.{0} Q.pair}

theorem Product.isZero (hv : Product G Q u X V) (hx : Subsingleton X.V) : Limits.IsZero V := by
  obtain ⟨f,_⟩ := hv
  exact (zero_iff V).mpr f.symm.injective.subsingleton

/-- The other Levi factors act by the same character. Connectedness
of the compact subgroup therefore identifies the two product modules
as soon as the actions on the distinguished factor are isomorphic. -/
theorem Product.iso (hv : Product G Q u X V) (hw : Product G Q u Y W)
    (e : X ≅ Y) : Nonempty (V ≅ W) := by
  obtain ⟨f,hf,_⟩ := hv
  obtain ⟨g,hg,_⟩ := hw
  let a := ((forgetLinear (P := G.pair)).mapIso e).toLinearEquiv
  let b := (f.symm.trans a).trans g
  have ha (x v) : a (X.action x v) = Y.action x (a v) := (morphism_intertwines e.hom).1 x v
  have hb (v) : b (f v) = g (a v) := by simp [b]
  refine ⟨isoOfLinearEquiv b ((show ConnectedPair Q.pair from Q.realized.connected).intertwines _ ?_)⟩
  intro x y
  obtain ⟨v,rfl⟩ := f.surjective y
  change b (V.action x (f v)) = W.action x (b (f v))
  rw [hf,map_add,map_smul,hb,hb,ha,hg]

end Nest.Within
end Upq.Aq
end
