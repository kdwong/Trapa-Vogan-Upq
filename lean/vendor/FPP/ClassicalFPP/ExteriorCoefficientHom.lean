import ClassicalFPP.RationalRelativeChain

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B W : Type*} {U U' : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup U'] [Module ℂ U']
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (d' : TauCeti.Comodule ℂ B U')

local instance coefficientChainsAddGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

/-- A colinear coefficient map induces a colinear map of exterior chain terms. -/
def exteriorCoefficientHom (f : letI := d; letI := d'; Hom ℂ B U U') (n : ℕ) :
    letI := rationalChainComodule c d n
    letI := rationalChainComodule c d' n
    Hom ℂ B (Chains W U n) (Chains W U' n) := by
  let _ := exteriorPowerComodule c n
  let _ := d
  let _ := d'
  exact Hom.tensorMap (Hom.id ℂ B (⋀[ℂ]^n W)) f

theorem exteriorCoefficientHom_toLinearMap
    (f : letI := d; letI := d'; Hom ℂ B U U') (n : ℕ) :
    letI := rationalChainComodule c d n
    letI := rationalChainComodule c d' n
    (exteriorCoefficientHom c d d' f n).toLinearMap =
      exteriorChainMap LinearMap.id f.toLinearMap n := by
  let _ := d
  let _ := d'
  exact chainMap_ext (fun v u ↦ by
    rw [exteriorChainMap_apply]
    rfl)

end ClassicalFPP.LieCochain

