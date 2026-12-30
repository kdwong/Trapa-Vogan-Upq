import ClassicalFPP.PolynomialCharacterTwist
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacters
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

noncomputable section

open UniversalEnvelopingAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L H : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing H] [LieAlgebra ℂ H]

local notation "U" => UniversalEnvelopingAlgebra ℂ

variable (χ : L →ₗ⁅ℂ⁆ ℂ) (t : ℂ)

private def characterTranslationLie : L →ₗ⁅ℂ⁆ U L where
  toLinearMap := (ι ℂ).toLinearMap +
    (Algebra.linearMap ℂ (U L)).comp (t • χ.toLinearMap)
  map_lie' := by
    intro x y
    have hχ : χ ⁅x, y⁆ = 0 := by rw [χ.map_lie, Ring.lie_def, mul_comm, sub_self]
    have hc (c : ℂ) (a : U L) : ⁅algebraMap ℂ (U L) c, a⁆ = 0 :=
      sub_eq_zero.mpr (Algebra.commutes c a)
    have hc' (a : U L) (c : ℂ) : ⁅a, algebraMap ℂ (U L) c⁆ = 0 :=
      sub_eq_zero.mpr (Algebra.commutes c a).symm
    change ι ℂ ⁅x, y⁆ + algebraMap ℂ (U L) (t * χ ⁅x, y⁆) =
      ⁅ι ℂ x + algebraMap ℂ (U L) (t * χ x), ι ℂ y + algebraMap ℂ (U L) (t * χ y)⁆
    simp only [hχ, mul_zero, map_zero, add_zero, add_lie, lie_add, hc, hc', zero_add,
      LieHom.map_lie]

/-- Translation by a scalar Lie algebra character on the enveloping algebra. -/
def characterTranslation : U L →ₐ[ℂ] U L :=
  lift ℂ (characterTranslationLie χ t)

@[simp] theorem characterTranslation_ι (x : L) :
    characterTranslation χ t (ι ℂ x) = ι ℂ x + algebraMap ℂ (U L) (t * χ x) := by
  rw [characterTranslation, lift_ι_apply]
  rfl

@[simp] theorem characterTranslation_zero :
    characterTranslation χ 0 = AlgHom.id ℂ (U L) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change characterTranslation χ 0 (ι ℂ x) = ι ℂ x
  simp only [characterTranslation_ι, zero_mul, map_zero, add_zero]

theorem characterTranslation_comp (s : ℂ) :
    (characterTranslation χ t).comp (characterTranslation χ s) =
      characterTranslation χ (t + s) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    characterTranslation_ι, map_add, AlgHom.commutes, add_mul]
  exact add_assoc _ _ _

/-- Translation is invertible, with inverse given by the opposite scalar. -/
def characterTranslationEquiv : U L ≃ₐ[ℂ] U L :=
  AlgEquiv.ofAlgHom (characterTranslation χ t) (characterTranslation χ (-t))
    (by rw [characterTranslation_comp, add_neg_cancel, characterTranslation_zero])
    (by rw [characterTranslation_comp, neg_add_cancel, characterTranslation_zero])

/-- The induced translation on the center of the enveloping algebra. -/
def characterTranslationCenter : Subalgebra.center ℂ (U L) →ₐ[ℂ]
    Subalgebra.center ℂ (U L) where
  toFun z := ⟨characterTranslation χ t z.val, by
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨a, rfl⟩ := (characterTranslationEquiv χ t).surjective b
    change characterTranslation χ t a * characterTranslation χ t z.val =
      characterTranslation χ t z.val * characterTranslation χ t a
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.property a]⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  commutes' c := Subtype.ext ((characterTranslation χ t).commutes c)

@[simp] theorem characterTranslationCenter_coe (z : Subalgebra.center ℂ (U L)) :
    (characterTranslationCenter χ t z : U L) = characterTranslation χ t z.val := rfl

theorem characterTranslation_natural (i : H →ₗ⁅ℂ⁆ L) :
    (characterTranslation χ t).comp (TauCeti.UniversalEnvelopingAlgebra.map ℂ i) =
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ i).comp (characterTranslation (χ.comp i) t) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    TauCeti.UniversalEnvelopingAlgebra.map_ι, characterTranslation_ι, map_add, AlgHom.commutes]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V)

theorem lift_characterTwistAt :
    lift ℂ (characterTwistAt V σ χ t) = (lift ℂ σ).comp (characterTranslation χ t) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x v
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply, lift_ι_apply,
    characterTranslation_ι, map_add, AlgHom.commutes, characterTwistAt_apply, LinearMap.add_apply]
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

end ClassicalFPP

