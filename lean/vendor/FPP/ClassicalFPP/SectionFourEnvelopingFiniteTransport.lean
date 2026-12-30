import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacterLieEquiv
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

/-- Finite generation over an enveloping algebra is preserved by a Lie
algebra equivalence, with the same underlying vector space. -/
theorem finite_enveloping_comp_lieEquiv
    {g h V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [AddCommGroup V] [Module ℂ V] (e : g ≃ₗ⁅ℂ⁆ h)
    (d : h →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hf : letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ d).toRingHom
      Module.Finite (UniversalEnvelopingAlgebra ℂ h) V) :
    letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ (d.comp e.toLieHom)).toRingHom
    Module.Finite (UniversalEnvelopingAlgebra ℂ g) V := by
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  have he : (UniversalEnvelopingAlgebra.lift ℂ d).comp E.toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ (d.comp e.toLieHom) := by
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    funext x
    change UniversalEnvelopingAlgebra.lift ℂ d (E (UniversalEnvelopingAlgebra.ι ℂ x)) = d (e x)
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
  letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ d).toRingHom
  letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ (d.comp e.toLieHom)).toRingHom
  letI : Module.Finite (UniversalEnvelopingAlgebra ℂ h) V := hf
  let f : V →ₛₗ[E.symm.toRingHom] V :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a v
        change (UniversalEnvelopingAlgebra.lift ℂ d) a v =
          (UniversalEnvelopingAlgebra.lift ℂ (d.comp e.toLieHom)) (E.symm a) v
        rw [← he]
        exact congrArg (fun u ↦ (UniversalEnvelopingAlgebra.lift ℂ d) u v)
          (E.apply_symm_apply a).symm }
  exact Module.Finite.of_surjective f Function.surjective_id

end ClassicalFPP.SectionFour
