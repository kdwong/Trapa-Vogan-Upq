import ClassicalFPP.CartanCompactKillingForm
import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.RationalFiniteDual

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => killingForm ℂ 𝔤
local notation "cK" => GKCoordinates.adjoint (P.compactLiePair hC)

include hC in
/-- Every algebraic compact point preserves the noncompact Cartan summand. -/
theorem noncompact_atPoint_mem (p : Coord →ₐ[ℂ] ℂ) {x : 𝔤} (hx : x ∈ P.p) :
    atPoint p P.adjoint x ∈ P.p := by
  apply (P.mem_noncompact_iff_killingForm_compact_zero _).mpr
  intro y
  let r : WithConv (Coord →ₐ[ℂ] ℂ) := toConv p
  let z := atPoint (r⁻¹).ofConv (cK) y
  have hzy : atPoint p (cK) z = y := by
    change atPoint r.ofConv (cK) (atPoint (r⁻¹).ofConv (cK) y) = y
    rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  have hz : atPoint p P.adjoint (z : 𝔤) = (y : 𝔤) :=
    (atPoint_natural p P.k.incl.toLinearMap (P.compactLiePair_adjoint hC) z).trans
      (congrArg P.k.incl hzy)
  have he := killingForm_of_equiv_apply (atPointLieEquiv p P.adjoint P.preservesBracket) x (z : 𝔤)
  simp only [atPointLieEquiv_apply] at he
  rw [hz] at he
  exact he.trans ((P.mem_noncompact_iff_killingForm_compact_zero x).mp hx z)

/-- The noncompact Cartan summand with the restricted rational compact coaction. -/
def noncompactAdjointSubcomodule :
    letI := P.adjoint
    TauCeti.Subcomodule ℂ Coord 𝔤 :=
  subcomoduleOfAlgebraicPoints hC P.adjoint P.p (fun p _ hx ↦ P.noncompact_atPoint_mem hC p hx)

/-- The rational compact adjoint coaction on the actual noncompact Cartan summand. -/
abbrev noncompactAdjointComodule : TauCeti.Comodule ℂ Coord P.p :=
  letI := P.adjoint
  (P.noncompactAdjointSubcomodule hC).instComodule

/-- The actual noncompact inclusion commutes with rational compact coactions. -/
theorem noncompactAdjointComodule_inclusion :
    P.p.subtype.rTensor Coord ∘ₗ (P.noncompactAdjointComodule hC).coact =
      P.adjoint.coact ∘ₗ P.p.subtype :=
  letI := P.adjoint
  (TauCeti.Subcomodule.subtype (P.noncompactAdjointSubcomodule hC)).map_coact

end ClassicalFPP.CartanPair
