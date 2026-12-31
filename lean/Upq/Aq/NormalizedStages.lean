import Upq.Aq.InnerCoinduction
import Upq.Aq.CoinductionTensor

/-! # Normalized coinduction in stages -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Compatible
open Within Outer
variable (h : Compatible P Q R u)

def twisted : PairCharacter P.N.parabolicPair :=
  restrictPairCharacterLie h.fineTwist h.incl h.nested

abbrev lineModule (W : Representations.{0} R.pair) :=
  pairCharacterTwist h.twisted (h.carry.obj (R.N.normalizedInflationFunctor.obj W))

variable {Z : Representations.{0} P.pair} {W : Representations.{0} R.pair}

theorem trace_projection (x : P.N.parabolic) :
    P.layout.traces (H.coords.lie (P.N.projection x).val) =
      P.layout.traces (H.coords.lie x.val) := by
  unfold Layout.traces
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) ?_
  exact (P.projection_entries x i i).trans (if_pos rfl)

theorem normalized_line (hz : P.character Z) (x : P.N.parabolic) (v : Z.V) :
    (P.N.normalizedInflationFunctor.obj Z).action x v = (twist P).differential x • v := by
  rw [normalized_action,hz.2.1,← add_smul,twist_diff,trace_projection]

theorem split_twist (x : P.N.parabolic) :
    (twist P).differential x = (twist R).differential (h.inner x) + h.twisted.differential x := by
  change _ = _ + (twist Q).differential (h.incl x)
  rw [twist_diff,twist_diff,twist_diff,h.line,h.determinant]
  have hi : h.inner x = ⟨u.corner G H x.val, ((h.upper _).mp x.property).2⟩ :=
    Subtype.ext (u.extract_eq G (h.incl x))
  rw [hi,corner_matrix]
  change _ + (_ + _) = _ + (_ + _)
  ac_rfl

def lineIso (hz : P.character Z) (hw : R.character W) :
    P.N.normalizedInflationFunctor.obj Z ≅ h.lineModule W := by
  letI := Module.finite_of_finrank_eq_succ hz.1
  letI := Module.finite_of_finrank_eq_succ hw.1
  let f := LinearEquiv.ofFinrankEq Z.V W.V (hz.1.trans hw.1.symm)
  refine isoOfLinearEquiv f
    ((show ConnectedPair P.N.parabolicPair from P.realized.connected).intertwines _ ?_)
  intro x v
  change f ((P.N.normalizedInflationFunctor.obj Z).action x v) = (h.lineModule W).action x (f v)
  rw [normalized_line hz,h.split_twist,map_smul,add_smul]
  unfold lineModule
  rw [pairCharacterTwist_action]
  exact congrArg (· + _) (normalized_line hw (h.inner x) (f v)).symm

abbrev coind := RationalCoinduction.lieCoinductionFunctor Q.N.parabolic
  P.N.ambientPair h.outerPair P.N.ambient_bracket h.inclusion.2 h.inclusion.1

abbrev innerCoind (W : Representations.{0} R.pair) :=
  h.intermediate (R.N.normalizedCoinductionFunctor.obj W)

def normalizedComparison (hz : P.character Z) (hw : R.character W) :
    P.N.normalizedCoinductionFunctor.obj Z ≅ h.coind.obj (h.innerCoind W) := by
  have h₁ := h.induced (R.N.stage.isCoinduced (R.N.normalizedInflationFunctor.obj W))
  have h₂ := pairCharacterTwist_coinduced h.fineTwist h.twisted h.incl
    ⟨rfl,fun _ ↦ rfl⟩ _ _ h₁
  have h₃ : IsCoinduced Q.N.parabolic.incl (h.innerCoind W) (h.coind.obj (h.innerCoind W)) :=
    RationalCoinduction.isCoinduced _ _ P.N.ambient_bracket
  have h₄ : IsCoinduced P.N.parabolic.incl (h.lineModule W) (h.coind.obj (h.innerCoind W)) :=
    transitive h.nested h.inclusion P.realized.connected P.realized.connected h₂ h₃
  exact Classical.choice ((P.N.stage.isCoinduced (P.N.normalizedInflationFunctor.obj Z)).nonempty_iso
    h₄ (h.lineIso hz hw))

end Compatible
end Upq.Aq.Nest
end
