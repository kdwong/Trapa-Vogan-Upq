import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.RationalRestrictedDual

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.CompactHecke

namespace ClassicalFPP.RationalComodule

variable {B U V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) (e : TauCeti.Comodule ℂ B W)
  (hB : AlgebraicPointsSeparate B)

local notation "H" => TauCeti.Comodule.Hom ℂ B
local notation "E" => fun c ↦ restrictedDualEvaluation c hB

/-- Restricted contragredience reverses exact sequences over a Hopf algebra
with a normalized left integral. -/
theorem restrictedDualTranspose_exact
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (f : letI := c; letI := d; H U V) (g : letI := d; letI := e; H V W)
    (h : Function.Exact f g) :
    Function.Exact (restrictedDualTranspose d hB e g) (restrictedDualTranspose c hB d f) := by
  let := c
  let := d
  let := e
  let := restrictedDualCoaction c hB
  let := restrictedDualCoaction d hB
  let := restrictedDualCoaction e hB
  intro t
  constructor
  · intro ht
    obtain ⟨s, hs, hsg⟩ := exists_colinear_generalized_inverse d e hB l hl h₁ g.toLinearMap g.map_coact
    let S : H W V := ⟨s, hs⟩
    refine ⟨restrictedDualTranspose e hB d S t, ?_⟩
    apply restrictedDualEvaluation_injective d hB
    apply LinearMap.ext
    intro v
    rw [restrictedDualTranspose_evaluation, restrictedDualTranspose_evaluation]
    have hv : g (v - s (g v)) = 0 := by
      change g.toLinearMap (v - s (g.toLinearMap v)) = 0
      rw [map_sub, hsg, sub_self]
    obtain ⟨u, hu⟩ := (h _).mp hv
    have he := (restrictedDualTranspose_evaluation c hB d f t u).symm
    rw [ht, map_zero, LinearMap.zero_apply, hu, map_sub] at he
    exact (sub_eq_zero.mp he).symm
  · rintro ⟨s, rfl⟩
    apply restrictedDualEvaluation_injective c hB
    apply LinearMap.ext
    intro u
    have hz : g (f u) = 0 := (h (f u)).mpr ⟨u, rfl⟩
    simp only [restrictedDualTranspose_evaluation, hz, map_zero, LinearMap.zero_apply]

end ClassicalFPP.RationalComodule
