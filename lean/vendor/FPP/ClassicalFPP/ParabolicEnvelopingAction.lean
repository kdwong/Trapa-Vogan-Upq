import ClassicalFPP.EnvelopingCoaction
import ClassicalFPP.ParabolicCompactGrading

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.EnvelopingCoaction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g h : Type*} [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- An injective equivariant Lie inclusion transfers bracket compatibility
to the restricted coaction. -/
theorem preservesBracket_of_injective (d : TauCeti.Comodule ℂ B h)
    (D : TauCeti.Comodule ℂ B g) (hD : PreservesBracket D) (j : h →ₗ⁅ℂ⁆ g)
    (hj : Function.Injective j)
    (hj_coact : (j.toLinearMap.rTensor B).comp d.coact = D.coact.comp j.toLinearMap) :
    PreservesBracket d := by
  intro x y
  let f := j.toLinearMap
  let p := TensorProduct.lift (LieAlgebra.ad ℂ h).toLinearMap
  let q := TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap
  let m := TensorProduct.map f f
  have hf (z : h) : f.rTensor B (d.coact z) = D.coact (j z) := LinearMap.congr_fun hj_coact z
  have hp : f.comp p = q.comp m := by
    apply TensorProduct.ext'
    intro x y
    exact j.map_lie x y
  apply Module.Flat.rTensor_preserves_injective_linearMap f hj
  change f.rTensor B (d.coact ⁅x, y⁆) =
    f.rTensor B (p.rTensor B (TauCeti.Comodule.tensorCombine (d.coact x ⊗ₜ[ℂ] d.coact y)))
  rw [hf, LieHom.map_lie, hD (j x) (j y), ← LinearMap.rTensor_comp_apply, hp, LinearMap.rTensor_comp_apply]
  have hn := LinearMap.congr_fun (TauCeti.Comodule.tensorCombine_natural (C := B) f f)
    (d.coact x ⊗ₜ[ℂ] d.coact y)
  change m.rTensor B (TauCeti.Comodule.tensorCombine (d.coact x ⊗ₜ[ℂ] d.coact y)) =
    TauCeti.Comodule.tensorCombine
      (TensorProduct.map (f.rTensor B) (f.rTensor B) (d.coact x ⊗ₜ[ℂ] d.coact y)) at hn
  rw [TensorProduct.map_tmul, hf, hf] at hn
  rw [hn]

end ClassicalFPP.EnvelopingCoaction

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The rational compact Levi action on the opposite nilradical. -/
def oppositeRadicalSubcomodule :
    letI := Q.ambientPair.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 := by
  let _ := Q.ambientPair.adjoint
  let S := Q.compactLevi_gradingPart {z | z.re < 0}
  have hS : S.toSubmodule = Q.oppositeRadical.toSubmodule :=
    (Q.compactLevi_gradingPart_toSubmodule _).trans Q.oppositeRadical_eq_gradingPart.symm
  refine TauCeti.Subcomodule.ofSubmodule Q.oppositeRadical.toSubmodule ?_
  rw [← hS]
  intro m hm
  exact S.coact_mem hm

@[implicit_reducible] def oppositeRadicalCoaction : TauCeti.Comodule ℂ B Q.oppositeRadical :=
  letI := Q.ambientPair.adjoint
  TauCeti.Subcomodule.instComodule Q.oppositeRadicalSubcomodule

theorem oppositeRadical_adjoint :
    (Q.oppositeRadical.incl.toLinearMap.rTensor B).comp Q.oppositeRadicalCoaction.coact =
      Q.ambientPair.adjoint.coact.comp Q.oppositeRadical.incl.toLinearMap :=
  letI := Q.ambientPair.adjoint
  (TauCeti.Subcomodule.subtype Q.oppositeRadicalSubcomodule).map_coact

theorem ambient_preservesBracket : EnvelopingCoaction.PreservesBracket Q.ambientPair.adjoint :=
  Q.compactLevi_bracket

theorem parabolic_preservesBracket : EnvelopingCoaction.PreservesBracket Q.parabolicPair.adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q.ambient_preservesBracket Q.q.incl
    Subtype.val_injective Q.parabolic_adjoint

theorem levi_preservesBracket : EnvelopingCoaction.PreservesBracket Q.leviPair.adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q.ambient_preservesBracket Q.l.incl
    Subtype.val_injective Q.levi_adjoint

theorem oppositeRadical_preservesBracket :
    EnvelopingCoaction.PreservesBracket Q.oppositeRadicalCoaction :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q.ambient_preservesBracket
    Q.oppositeRadical.incl Subtype.val_injective Q.oppositeRadical_adjoint

theorem opposite_preservesBracket : EnvelopingCoaction.PreservesBracket Q.oppositePair.adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q.ambient_preservesBracket
    Q.oppositeParabolic.incl Subtype.val_injective Q.oppositePair_adjoint

abbrev ambientEnvelopingCoaction : TauCeti.Comodule ℂ B (U 𝔤) :=
  EnvelopingCoaction.comodule Q.ambientPair.adjoint Q.ambient_preservesBracket

abbrev parabolicEnvelopingCoaction : TauCeti.Comodule ℂ B (U Q.q) :=
  EnvelopingCoaction.comodule Q.parabolicPair.adjoint Q.parabolic_preservesBracket

abbrev leviEnvelopingCoaction : TauCeti.Comodule ℂ B (U Q.l) :=
  EnvelopingCoaction.comodule Q.leviPair.adjoint Q.levi_preservesBracket

abbrev oppositeRadicalEnvelopingCoaction : TauCeti.Comodule ℂ B (U Q.oppositeRadical) :=
  EnvelopingCoaction.comodule Q.oppositeRadicalCoaction Q.oppositeRadical_preservesBracket

abbrev oppositeEnvelopingCoaction : TauCeti.Comodule ℂ B (U Q.oppositeParabolic) :=
  EnvelopingCoaction.comodule Q.oppositePair.adjoint Q.opposite_preservesBracket

end ClassicalFPP.ProperThetaStableParabolic
