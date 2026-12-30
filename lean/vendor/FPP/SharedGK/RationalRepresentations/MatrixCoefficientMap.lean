import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
import TauCeti.Algebra.Coalgebra.Comodule.Regular

noncomputable section
open TauCeti.Comodule
namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]

/-- The existing matrix coefficient map is a morphism to the original regular comodule. -/
def matrixCoefficientHom (φ : Module.Dual ℂ V) : Hom ℂ B V B :=
  ⟨matrixCoefficientLinear (C := B) φ,
    LinearMap.ext fun v ↦ (comul_matrixCoefficient (C := B) φ v).symm⟩

end ClassicalFPP.RationalComodule
