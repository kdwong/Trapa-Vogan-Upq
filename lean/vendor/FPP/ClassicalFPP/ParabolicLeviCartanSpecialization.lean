import ClassicalFPP.CartanPBWRetraction
import ClassicalFPP.ParabolicLeviPositiveProjection
import ClassicalFPP.CentralFactorEvaluation
import ClassicalFPP.CentralShiftPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacterLieEquiv

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerived_isKilling leviDerivedCartan_isCartan

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "D" => Q.leviDerived
local notation "hD" => Q.leviDerivedCartan
local notation "C_D" => Q.leviDerivedPositiveCartan
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- Specialize the Levi center to a scalar character and retain the derived factor. -/
def specializeLeviEnveloping (η : Module.Dual ℂ Q.leviCenter) : U Q.l →ₐ[ℂ] U D :=
  (specializeCentralFactor η).comp (Umap Q.leviCenterDerivedEquiv.symm.toLieHom)

/-- The same specialization restricted to the enveloping center. -/
def specializeLeviCenter (η : Module.Dual ℂ Q.leviCenter) : Z (U Q.l) →ₐ[ℂ] Z (U D) :=
  (specializeCentralFactorOnCenter η).comp
    (envelopingCenterMapOfLieEquiv Q.leviCenterDerivedEquiv.symm)

theorem specializeLeviCenter_coe (η : Module.Dual ℂ Q.leviCenter) (z : Z (U Q.l)) :
    (Q.specializeLeviCenter η z : U D) = Q.specializeLeviEnveloping η z.val := rfl

@[simp] theorem specializeLeviEnveloping_ι (η : Module.Dual ℂ Q.leviCenter) (x : Q.l) :
    Q.specializeLeviEnveloping η (ι ℂ x) =
      ι ℂ (Q.leviDerivedProjection x) + algebraMap ℂ (U D) (η (Q.leviCenterProjection x)) := by
  unfold specializeLeviEnveloping
  rw [AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι, specializeCentralFactor_ι]
  rfl

private def leviCartanToFactors : Q.C.h →ₗ⁅ℂ⁆ Q.leviCenter × hD :=
  (Q.leviCenterProjection.comp j).prod
    { Q.leviDerivedCartanProjection with
      map_lie' := by
        intro x y
        rw [LieModule.IsTrivial.trivial x y, LieModule.IsTrivial.trivial]
        exact map_zero Q.leviDerivedCartanProjection }

/-- The scalar specialization on the original Cartan enveloping algebra. -/
def specializeLeviCartan (η : Module.Dual ℂ Q.leviCenter) : U Q.C.h →ₐ[ℂ] U hD :=
  (specializeCentralFactor η).comp (Umap Q.leviCartanToFactors)

@[simp] theorem specializeLeviCartan_ι (η : Module.Dual ℂ Q.leviCenter) (x : Q.C.h) :
    Q.specializeLeviCartan η (ι ℂ x) =
      ι ℂ (Q.leviDerivedCartanProjection x) +
        algebraMap ℂ (U hD) (η (Q.leviCenterProjection (j x))) := by
  unfold specializeLeviCartan
  rw [AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι, specializeCentralFactor_ι]
  rfl

theorem specializeLeviEnveloping_comp_cartan (η : Module.Dual ℂ Q.leviCenter) :
    (Q.specializeLeviEnveloping η).comp (Umap j) =
      (Umap (hD).incl).comp (Q.specializeLeviCartan η) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change Q.specializeLeviEnveloping η (Umap j (ι ℂ x)) =
    Umap (hD).incl (Q.specializeLeviCartan η (ι ℂ x))
  simp only [TauCeti.UniversalEnvelopingAlgebra.map_ι, specializeLeviEnveloping_ι,
    specializeLeviCartan_ι, map_add, AlgHom.commutes]
  rfl

theorem cartanEnvelopingEvaluation_comp_specializeLeviCartan
    (η : Module.Dual ℂ Q.leviCenter) (ν : Module.Dual ℂ hD) :
    (cartanEnvelopingEvaluation ν).comp (Q.specializeLeviCartan η) =
      cartanEnvelopingEvaluation
        (ν.comp Q.leviDerivedCartanProjection +
          η.comp (Q.leviCenterProjection.comp j).toLinearMap) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    specializeLeviCartan_ι, map_add, AlgHom.commutes, cartanEnvelopingEvaluation_ι,
    LinearMap.add_apply, LinearMap.comp_apply]
  rfl

section CartanProjection

variable (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)


/-- Specialization at a character of the Levi center commutes with the opposite
Cartan projection characterized by the positive root congruence. -/
theorem oppositeProjection_specializeLeviCenter
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v})
    (η : Module.Dual ℂ Q.leviCenter) (z : Z (U Q.l)) :
    (C_D).oppositeProjection (Q.specializeLeviCenter η z) = Q.specializeLeviCartan η (p z) := by
  let E := Q.specializeLeviEnveloping η
  let J := Submodule.span ℂ {u : U D |
    ∃ (x : Q.leviDerivedPositiveRootSubalgebra) (v : U D), u = ι ℂ (x : D) * v}
  have hm : (Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l),
        u = ι ℂ (x : Q.l) * v}).map E.toLinearMap ≤ J := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x, v, rfl⟩, rfl⟩
    obtain ⟨hz, hx⟩ := Q.leviPositiveRootSubalgebra_projections x
    apply Submodule.subset_span
    refine ⟨⟨Q.leviDerivedProjection x, hx⟩, E v, ?_⟩
    change Q.specializeLeviEnveloping η (ι ℂ (x : Q.l) * v) =
      ι ℂ (Q.leviDerivedProjection x) * E v
    rw [map_mul, specializeLeviEnveloping_ι, hz, map_zero, map_zero, add_zero]
  apply (C_D).oppositeProjection_eq_of_positive_congruence
  have h := hm ⟨_, hp z, rfl⟩
  change E (z.val - Umap j (p z)) ∈ J at h
  have hi := DFunLike.congr_fun (Q.specializeLeviEnveloping_comp_cartan η) (p z)
  change E (Umap j (p z)) = Umap (hD).incl (Q.specializeLeviCartan η (p z)) at hi
  rw [map_sub, hi] at h
  exact h

/-- The shifted infinitesimal character after specializing the Levi center
has the derived parameter in the derived Cartan and the prescribed character
on the central directions. -/
theorem centralCharacter_specializeLeviCenter
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v})
    (η : Module.Dual ℂ Q.leviCenter)
    (ν : Module.Dual ℂ hD) (z : Z (U Q.l)) :
    (C_D).centralCharacter ν (Q.specializeLeviCenter η z) =
      cartanEnvelopingEvaluation ((ν.comp Q.leviDerivedCartanProjection +
        η.comp (Q.leviCenterProjection.comp j).toLinearMap) + Q.rhoL) (p z) := by
  let rho : Module.Dual ℂ hD := (C_D).rho
  change cartanEnvelopingEvaluation (ν + rho)
    ((C_D).oppositeProjection (Q.specializeLeviCenter η z)) = _
  rw [Q.oppositeProjection_specializeLeviCenter p hp]
  have h := DFunLike.congr_fun
    (Q.cartanEnvelopingEvaluation_comp_specializeLeviCartan η (ν + rho)) (p z)
  change cartanEnvelopingEvaluation (ν + rho) (Q.specializeLeviCartan η (p z)) =
    cartanEnvelopingEvaluation ((ν + rho).comp Q.leviDerivedCartanProjection +
      η.comp (Q.leviCenterProjection.comp j).toLinearMap) (p z) at h
  rw [h]
  have he : (ν + rho).comp Q.leviDerivedCartanProjection +
      η.comp (Q.leviCenterProjection.comp j).toLinearMap =
        (ν.comp Q.leviDerivedCartanProjection +
          η.comp (Q.leviCenterProjection.comp j).toLinearMap) + Q.rhoL := by
    apply LinearMap.ext
    intro x
    change ν (Q.leviDerivedCartanProjection x) + rho (Q.leviDerivedCartanProjection x) +
        η (Q.leviCenterProjection (j x)) =
      ν (Q.leviDerivedCartanProjection x) + η (Q.leviCenterProjection (j x)) + Q.rhoL x
    have hr : Q.rhoL = rho.comp Q.leviDerivedCartanProjection := Q.rhoL_eq_leviDerivedRho_comp
    rw [show Q.rhoL x = rho (Q.leviDerivedCartanProjection x) from LinearMap.congr_fun hr x]
    abel
  rw [he]

end CartanProjection

end ClassicalFPP.ProperThetaStableParabolic
