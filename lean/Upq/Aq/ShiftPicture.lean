import Upq.Aq.TranslatedTriangles
import Upq.Aq.Correspondence
import Upq.Aq.LargeFlag
import Upq.PolynomialDescent

/-! # Equation (32) with a half-integral origin -/

noncomputable section
open ClassicalFPP LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq
open Angular
variable {p q : ℕ} {A : Order q} {L : Space q} {r : ℤ}
  {G : UnitaryPair p q} {M : Representations.{0} G.pair}

theorem translated_entry {C : Picture G M (Angular.translate A.γ r)}
    {a : Axes p q} (f : a.Differential (G.units M) (Angular.translate A.γ r) A.ν A.σ C.ev)
    {S : L.Bundle →ₗ[ℂ] M.V} {x : L.Bundle}
    (hs : C.Represents (L := L.defining.twist r) S x) (hl : L.Rational) (z : ℝ) :
    C.Represents (L := L.defining.twist r)
      (L.auxiliary (G.units M) (z+(r:ℝ)/2) S) (A.P L z x) := by
  have he (R : L.Bundle →ₗ[ℂ] M.V) (v : L.Bundle) :
      C.Represents (L := (L.twist r).defining) R v ↔ C.Represents (L := L.defining.twist r) R v :=
    (congrArg (fun E ↦ C.Represents (L := { L.defining with E := E }) R v)
      (funext fun i ↦ funext fun j ↦ LinearMap.ext (define_twist L r i j))).to_iff
  rw [← he,← triangle_twist A L r]
  exact ((he S x).mpr hs).shifted f (hl.twist r) z

end Upq.Aq
