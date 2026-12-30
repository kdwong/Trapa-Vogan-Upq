import ClassicalFPP.HomAlongCoaction

noncomputable section
namespace ClassicalFPP.RationalComodule
open TauCeti.Comodule
variable {A U V : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {a a' : TauCeti.Comodule ℂ A U} {b b' : TauCeti.Comodule ℂ A V}

/-- A nonzero compact intertwiner remains nonzero after identifying
two descriptions of the same coactions. -/
theorem homAlongCoaction_ne_zero (ha : a = a') (hb : b = b')
    (f : linearIntertwiners a b) (hf : letI := a; letI := b; (show Hom ℂ A U V from f) ≠ 0) :
    letI := a'; letI := b'; (show Hom ℂ A U V from homAlongCoaction ha hb f) ≠ 0 := by
  subst a' b'
  exact hf

end ClassicalFPP.RationalComodule
