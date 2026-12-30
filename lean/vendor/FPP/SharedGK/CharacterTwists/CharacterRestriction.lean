import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.Characters
import ClassicalFPP.PairCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A B g h : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]

/-- Compatibility of the group character and its differential with restriction. -/
def PairCharactersCompatible (χ : PairCharacter P) (ψ : PairCharacter Q)
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B) : Prop :=
  r (χ.value : A) = (ψ.value : B) ∧ ∀ x, χ.differential (j x) = ψ.differential x

/-- Character compatibility is preserved by taking the actual inverse characters. -/
theorem pairCharactersCompatible_inverse (χ : PairCharacter P) (ψ : PairCharacter Q)
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B) (hc : PairCharactersCompatible χ ψ j r) :
    PairCharactersCompatible (inversePairCharacter χ) (inversePairCharacter ψ) j r := by
  constructor
  · change r (χ.value⁻¹ : GroupLike ℂ A) = (ψ.value⁻¹ : GroupLike ℂ B)
    have he : r (χ.value⁻¹ : GroupLike ℂ A) * (ψ.value : B) = 1 := by
      rw [← hc.1, ← map_mul]
      rw [GroupLike.val_inv, χ.value.isGroupLikeElem_val.antipode_mul_cancel, map_one]
    calc
      r (χ.value⁻¹ : GroupLike ℂ A) =
          (r (χ.value⁻¹ : GroupLike ℂ A) * (ψ.value : B)) * (ψ.value⁻¹ : GroupLike ℂ B) := by
        simp only [mul_assoc, GroupLike.val_inv,
          ψ.value.isGroupLikeElem_val.mul_antipode_cancel, mul_one]
      _ = _ := by rw [he, one_mul]
  · intro x
    change -χ.differential (j x) = -ψ.differential x
    rw [hc.2]

private theorem characterShift_injective_restriction {V : Type*}
    [AddCommGroup V] [Module ℂ V] (c : GroupLike ℂ B) :
    Function.Injective (RationalComodule.shift V (c : B)) := by
  have he : (RationalComodule.shift V (antipode ℂ (c : B))).comp
      (RationalComodule.shift V (c : B)) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v b
    change v ⊗ₜ[ℂ] ((b * (c : B)) * antipode ℂ (c : B)) = v ⊗ₜ[ℂ] b
    rw [mul_assoc, c.isGroupLikeElem_val.mul_antipode_cancel, mul_one]
  intro x y hxy
  have e := congrArg (RationalComodule.shift V (antipode ℂ (c : B))) hxy
  simpa only [← LinearMap.comp_apply, he, LinearMap.id_apply] using e

private theorem characterTwist_restriction_colinear_iff {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c : GroupLike ℂ A) (d : GroupLike ℂ B) (r : A →ₐ[ℂ] B)
    (hc : r (c : A) = (d : B))
    (dU : TauCeti.Comodule ℂ A U) (dV : TauCeti.Comodule ℂ B V) (f : U →ₗ[ℂ] V) :
    (letI := dU; letI := dV
     (RationalComodule.twist (V := V) d).coact.comp f =
       (TensorProduct.map f r.toLinearMap).comp (RationalComodule.twist (V := U) c).coact) ↔
      dV.coact.comp f = (TensorProduct.map f r.toLinearMap).comp dU.coact := by
  letI := dU
  letI := dV
  have hn (z : U ⊗[ℂ] A) :
      RationalComodule.shift V (d : B) (TensorProduct.map f r.toLinearMap z) =
        TensorProduct.map f r.toLinearMap (RationalComodule.shift U (c : A) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul v a =>
      change f v ⊗ₜ[ℂ] (r a * (d : B)) = f v ⊗ₜ[ℂ] r (a * (c : A))
      rw [map_mul, hc]
  constructor
  · intro he
    apply LinearMap.ext
    intro v
    apply characterShift_injective_restriction d
    exact (LinearMap.congr_fun he v).trans (hn (dU.coact v)).symm
  · intro he
    apply LinearMap.ext
    intro v
    exact (congrArg (RationalComodule.shift V (d : B))
      (LinearMap.congr_fun he v)).trans (hn (dU.coact v))

/-- Compatible twists preserve precisely the intertwiners for the original
Lie inclusion and compact restriction map. -/
theorem pairCharacterTwist_restriction_iff (χ : PairCharacter P) (ψ : PairCharacter Q)
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B) (hc : PairCharactersCompatible χ ψ j r)
    (X : Representations.{u} P) (Y : Representations.{u} Q) (f : X.V →ₗ[ℂ] Y.V) :
    Representations.IntertwinesRestriction j r.toLinearMap
      (pairCharacterTwist χ X) (pairCharacterTwist ψ Y) f ↔
        Representations.IntertwinesRestriction j r.toLinearMap X Y f := by
  constructor
  · intro he
    have hcol := he.2
    unfold Representations.coact at hcol
    rw [pairCharacterTwist_coaction, pairCharacterTwist_coaction] at hcol
    refine ⟨?_, (characterTwist_restriction_colinear_iff χ.value ψ.value r hc.1
      X.coaction Y.coaction f).mp hcol⟩
    intro x v
    have h := he.1 x v
    change f ((pairCharacterTwist χ X).action (j x) v) =
      (pairCharacterTwist ψ Y).action x (f v) at h
    rw [pairCharacterTwist_action, pairCharacterTwist_action, map_add, map_smul, hc.2] at h
    exact add_right_cancel h
  · intro he
    refine ⟨?_, ?_⟩
    swap
    · unfold Representations.coact
      rw [pairCharacterTwist_coaction, pairCharacterTwist_coaction]
      exact (characterTwist_restriction_colinear_iff χ.value ψ.value r hc.1
        X.coaction Y.coaction f).mpr he.2
    intro x v
    change f ((pairCharacterTwist χ X).action (j x) v) =
      (pairCharacterTwist ψ Y).action x (f v)
    rw [pairCharacterTwist_action, pairCharacterTwist_action, map_add, map_smul, hc.2]
    exact congrArg (fun z ↦ z + ψ.differential x • f v) (he.1 x v)

/-- Precomposition with an original pair intertwiner retains restriction equivariance. -/
theorem pairRestriction_comp_source (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    {X X' : Representations.{u} P} {Y : Representations.{u} Q}
    {f : X.V →ₗ[ℂ] X'.V} {k : X'.V →ₗ[ℂ] Y.V}
    (hk : Representations.IntertwinesRestriction j r X' Y k) (hf : X.Intertwines X' f) :
    Representations.IntertwinesRestriction j r X Y (k.comp f) := by
  refine ⟨?_, ?_⟩
  · intro x v
    exact (congrArg k (hf.1 (j x) v)).trans (hk.1 x (f v))
  · rw [← LinearMap.comp_assoc, hk.2, LinearMap.comp_assoc, hf.2,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]

/-- Postcomposition with an original pair intertwiner retains restriction equivariance. -/
theorem pairRestriction_comp_target (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    {X : Representations.{u} P} {Y Y' : Representations.{u} Q}
    {f : X.V →ₗ[ℂ] Y.V} {k : Y.V →ₗ[ℂ] Y'.V}
    (hk : Y.Intertwines Y' k) (hf : Representations.IntertwinesRestriction j r X Y f) :
    Representations.IntertwinesRestriction j r X Y' (k.comp f) := by
  refine ⟨?_, ?_⟩
  · intro x v
    exact (congrArg k (hf.1 x v)).trans (hk.1 x (f v))
  · rw [← LinearMap.comp_assoc, hk.2, LinearMap.comp_assoc, hf.2,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- Moving a compatible character twist to the source by its inverse is
an equivalence for the actual restricted intertwining maps. -/
theorem pairCharacterTwist_move_right_restriction (χ : PairCharacter P) (ψ : PairCharacter Q)
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B) (hc : PairCharactersCompatible χ ψ j r)
    (X : Representations.{u} P) (Y : Representations.{u} Q) (f : X.V →ₗ[ℂ] Y.V) :
    Representations.IntertwinesRestriction j r.toLinearMap X (pairCharacterTwist ψ Y) f ↔
      Representations.IntertwinesRestriction j r.toLinearMap
        (pairCharacterTwist (inversePairCharacter χ) X) Y f := by
  constructor
  · intro hf
    have h := (pairCharacterTwist_restriction_iff (inversePairCharacter χ) (inversePairCharacter ψ)
      j r (pairCharactersCompatible_inverse χ ψ j r hc) X (pairCharacterTwist ψ Y) f).mpr hf
    simpa only [LinearMap.id_comp] using pairRestriction_comp_target j r.toLinearMap
      (pairCharacterTwist_inverse_intertwines ψ Y).1 h
  · intro hf
    have h := (pairCharacterTwist_restriction_iff χ ψ j r hc
      (pairCharacterTwist (inversePairCharacter χ) X) Y f).mpr hf
    simpa only [LinearMap.comp_id] using pairRestriction_comp_source j r.toLinearMap h
      (pairCharacterTwist_reverse_inverse_intertwines χ X).2

end ClassicalFPP
