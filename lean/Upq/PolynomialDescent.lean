import Upq.MultiplicityPolynomial
import Upq.Correspondence
import Upq.ExchangeIdentity

/-! # The auxiliary polynomial on the simple quotient -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}

namespace UnitaryPair.SimpleQuotient
variable (Y : G.SimpleQuotient T)

theorem unit_map (i j : Index p n) (v : T.V) :
    Y.map (G.units T i j v) = G.units Y.Y i j (Y.map v) := Y.lie _ _

theorem quad_map (s : ℝ) (i j : Fin n) (v : T.V) :
    Y.map (quad (G.units T) s i j v) = quad (G.units Y.Y) s i j (Y.map v) := by
  rw [quad_apply,quad_apply]
  split <;> simp only [CB,Axes.D,map_add,map_sub,map_smul,map_sum,map_zero,
    LinearMap.sum_apply,Module.End.mul_apply,Y.unit_map]

theorem auxiliary_map {L : Space n} (z : ℝ) (S : L.Bundle →ₗ[ℂ] T.V) :
    Y.map.comp (L.auxiliary (G.units T) z S) =
      L.auxiliary (G.units Y.Y) z (Y.map.comp S) := by
  apply L.column_ext
  intro i v
  simp only [LinearMap.comp_apply,Space.auxiliary_apply,map_sum,Y.quad_map]

end UnitaryPair.SimpleQuotient

namespace Angular.Order.Realization
variable {A : Order n} {L : Space n} {F : A.Realization}
  {S R : L.Bundle →ₗ[ℂ] F.Y.Y.V} {x y : L.Bundle}

theorem Represents.polynomial (hs : F.Represents L.defining S x) (hl : L.Rational) (z : ℝ) :
    F.Represents L.defining (L.auxiliary F.E z S) (A.P L z x) := by
  obtain ⟨U,hu,rfl⟩ := hs
  exact ⟨_,hu.polynomial F.differential hl z,F.Y.auxiliary_map (L := L) z U⟩

theorem Represents.poly_trace (hs : F.Represents L.defining S x) (hr : F.Represents L.defining R y)
    (hl : L.Rational) (z : ℝ) :
    tracePair L.defining F.H.toForm S (L.auxiliary F.E z R) =
      ⟪A.H L.defining (A.P L z y),x⟫_ℂ :=
  hs.trace (hr.polynomial hl z) hl.defining

end Angular.Order.Realization
end Upq
