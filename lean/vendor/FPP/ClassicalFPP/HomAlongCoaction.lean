import SharedGK.Modules.Basic
import ClassicalFPP.RationalFiniteDual

noncomputable section
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {C U V : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {a a' : TauCeti.Comodule ℂ C U} {b b' : TauCeti.Comodule ℂ C V}

abbrev linearIntertwiners (c : TauCeti.Comodule ℂ C U) (d : TauCeti.Comodule ℂ C V) :=
  letI := c
  letI := d
  Hom ℂ C U V

private def replaceActions (ha : a = a') (hb : b = b') (f : linearIntertwiners a b) :
    linearIntertwiners a' b' := by
  letI := a
  letI := b
  let l := f.toLinearMap
  have h : l.rTensor C ∘ₗ a.coact = b.coact ∘ₗ l := f.map_coact
  letI := a'
  letI := b'
  exact ⟨l, (show l.rTensor C ∘ₗ a'.coact = b'.coact ∘ₗ l from by rw [← ha, ← hb]; exact h)⟩

/-- Rewriting the coactions on the two spaces preserves each linear intertwiner. -/
def homAlongCoaction (ha : a = a') (hb : b = b') :
    linearIntertwiners a b ≃ₗ[ℂ] linearIntertwiners a' b' where
  toFun := replaceActions ha hb
  invFun := replaceActions ha.symm hb.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ClassicalFPP.RationalComodule
