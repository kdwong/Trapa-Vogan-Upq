import Upq.Aq.LeviReductive
import Upq.Aq.CompactCochain
import Upq.Aq.PowerModule

/-! # The connected pair structures on the two compact groups -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Rows
namespace RowProjection
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝓘" => Fin (p+q)

section
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

theorem full (G : UnitaryPair p q) : ConnectedPair (Rows.pair G) :=
  CompactProduct.connectedPair G

variable (P : Parabolic G J)

theorem finite : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ P.B) :=
  finiteTangent P.pair

theorem levi : ConnectedPair P.compactAtLevi := P.realized.connected

theorem tangent (D : AlgebraicGroupLieAlgebra ℂ P.B) (i j) :
    G.coords.lie (P.compactAtLevi.inclusion D).val i j =
      tangentFunctional P.B D (P.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) := by
  change G.coords.lie (G.pair.inclusion (coordinateTangentMap P.N.compact.coordinate D)) i j = _
  rw [MatrixPair.tangent, coordinateTangentMap_functional]
  rfl
end

section
/-! ## Descent of selected row coordinates through the compact Levi quotient -/

local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

variable (P : Parabolic G J) (b : Bool) (c : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] B)
  (h : ∀ i j, P.layout.block i ≠ P.layout.block j →
    mapRows b G c (G.coords.compactCoordinateMatrix i j) = 0)

def through : P.B →ₐc[ℂ] B := (P.realized.descend (mapRows b G c) h).val

theorem through_entry (i j) :
    through P b c h (P.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) =
    if keep p b i then c (G.coords.compactCoordinateMatrix i j) else
      (1 : Matrix (𝓘) (𝓘) B) i j :=
  ((P.realized.descend (mapRows b G c) h).property _).trans (apply_entry b G c i j)
end

end RowProjection
end Upq.Aq

end
