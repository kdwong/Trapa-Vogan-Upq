import Upq.Aq.Separate
import Upq.Aq.InducingLine
import ClassicalFPP.SectionSixUnitaryDefiningPair

/-! # Translation of exponents and the ambient determinant character -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}


open CategoryTheory

namespace Layout
variable (k : ℤ)

def shiftIndex (J : Columns) (k : ℤ) : Fin J.length ≃ Fin (shift k J).length :=
  finCongr (by simp [shift])

theorem shift_col (t : Fin J.length) :
    (shift k J)[shiftIndex J k t] = J[t].shift k := by
  simp [shift,shiftIndex]
  rfl

theorem shift_exp (t : Fin J.length) :
    exponent (shift k J) (shiftIndex J k t) = exponent J t + k := by
  have hr : (shift k J).drop ((shiftIndex J k t).val + 1) = shift k (J.drop (t.val + 1)) :=
    List.map_drop.symm
  rw [exponent,shift_col,hr,rank_shift,exponent]
  simp only [Column.shift]
  ring

end Layout

namespace DetPower
variable (G) (k : ℤ)
local notation "𝓐" => ℂ ⊗[ℝ] G.A₀

abbrev defining := unitaryCoordinateDefiningGKModule G.coords

def ambient : PairCharacter G.pair := character (defining G) k

theorem ambient_diff (x : G.g) :
    (ambient G k).differential x = (k:ℂ) * (G.coords.lie x).trace := by
  cases k with
  | ofNat t =>
    rw [Int.ofNat_eq_natCast,Int.cast_natCast]
    exact unitaryCoordinateDeterminantCharacter_differential G.coords t x
  | negSucc t =>
    rw [Int.cast_negSucc,neg_mul]
    exact congrArg Neg.neg (unitaryCoordinateDeterminantCharacter_differential G.coords (t+1) x)

theorem ambient_value (b : 𝓐 →ₐ[ℂ] ℂ) :
    b ((ambient G k).value : 𝓐) = (G.coords.compactCoordinateMatrix.map b).det ^ k := by
  cases k with
  | ofNat t =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact unitaryCoordinateDeterminantCharacter_point G.coords t b
  | negSucc t =>
    rw [ambient,character,inverse_value,zpow_negSucc]
    exact congrArg Inv.inv (unitaryCoordinateDeterminantCharacter_point G.coords (t+1) b)

abbrev line : Representations.{0} G.pair := (ambient G k).line

instance line_finite : FiniteDimensional ℂ (line G k).V :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

theorem line_action (x : G.g) (v : (line G k).V) :
    (line G k).action x v = ((k:ℂ) * (G.coords.lie x).trace) • v := by
  rw [← ambient_diff G k x]
  exact (ambient G k).line_action x v

theorem line_irreducible : (line G k).IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial ℂ),?_⟩
  intro S _
  let := (line G k).coaction
  let : IsSimpleOrder (Submodule ℂ (line G k).V) := inferInstanceAs (IsSimpleOrder (Submodule ℂ ℂ))
  exact (eq_bot_or_eq_top S.toSubmodule).imp
    TauCeti.Subcomodule.toSubmodule_eq_bot.mp TauCeti.Subcomodule.toSubmodule_eq_top.mp

end DetPower
end Upq.Aq
