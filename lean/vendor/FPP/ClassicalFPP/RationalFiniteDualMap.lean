import SharedGK.Modules.Basic
import ClassicalFPP.RationalFiniteDual

noncomputable section

open TauCeti.Comodule WithConv

namespace ClassicalFPP.RationalComodule

variable {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)

/-- The ordinary transpose of a finite rational comodule map is colinear
for the ordinary contragredient coactions. -/
def finiteDualHom (f : letI := c; letI := d; Hom ℂ B U V) :
    letI := finiteDual d hB
    letI := finiteDual c hB
    Hom ℂ B (Module.Dual ℂ V) (Module.Dual ℂ U) := by
  letI := finiteDual d hB
  letI := finiteDual c hB
  refine ⟨f.toLinearMap.dualMap, colinear_of_algebraicPoints hB _ ?_⟩
  intro p φ
  apply LinearMap.ext
  intro u
  let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  change (atPoint q.ofConv (finiteDual d hB) φ) (f.toLinearMap u) =
    (atPoint q.ofConv (finiteDual c hB) (f.toLinearMap.dualMap φ)) u
  rw [finiteDual_atPoint, finiteDual_atPoint]
  exact congrArg φ (atPoint_natural (q⁻¹).ofConv f.toLinearMap f.map_coact u)

@[simp] theorem finiteDualHom_toLinearMap (f : letI := c; letI := d; Hom ℂ B U V) :
    letI := finiteDual d hB
    letI := finiteDual c hB
    (finiteDualHom c d hB f).toLinearMap = f.toLinearMap.dualMap := rfl

end ClassicalFPP.RationalComodule
