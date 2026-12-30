import ClassicalFPP.SectionFourCompactFactorEquivalence
import ClassicalFPP.SectionFourCompactFactorCoalgebra

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (p q : ℕ) (a : ℝ)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

/-- The full coordinate isomorphism for the actual original compact
Levi factor respects comultiplication and counit. -/
def compactFactorHopfEquiv (ha : 0 < a) : T ≃ₐc[ℂ] B :=
  (BialgEquiv.ofAlgEquiv (compactFactorCoordinateEquiv p q a ha).symm
    (compactFactorReverseCoordinateHom_counit p q a)
    (compactFactorReverseCoordinateHom_comul p q a)).symm

theorem compactFactorHopfEquiv_toAlgEquiv (ha : 0 < a) :
    (compactFactorHopfEquiv p q a ha).toAlgEquiv = compactFactorCoordinateEquiv p q a ha := by
  ext x
  rfl

end ClassicalFPP.SectionFour
