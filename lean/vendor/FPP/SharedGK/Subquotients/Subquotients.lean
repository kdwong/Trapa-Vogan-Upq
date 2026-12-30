import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.Reductivity
import SharedGK.Subquotients.Subobjects
import SharedGK.Subquotients.Multiplicities

/-! Descent of admissibility to subquotients. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {L M : Representations.{u} P}

local instance {V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ A V W) := Module.addCommMonoidToAddCommGroup ℂ

variable (hred : IsLinearlyReductive.{u} A)

include hred in
/-- Finiteness descends along a joint subquotient. The source need
neither be simple nor be finitely generated over the enveloping algebra. -/
theorem admissible_of_subquotient
    (hsub : Representations.IsSubquotient L M) (hfinite : FiniteTypeMultiplicities M.coaction) :
    FiniteTypeMultiplicities L.coaction := by
  obtain ⟨S, i, q, hi, hq⟩ := hsub
  have h := (R.multiplicities_iff M.coaction).mpr hfinite
  rw [M.action_coaction] at h
  apply (R.multiplicities_iff L.coaction).mp
  rw [L.action_coaction]
  have hS := h.of_injective (Hom.group (GK.intertwiner i S.joint_eq.symm M.joint_eq.symm)) hi
  exact hS.of_surjective (S.isGK.1.semisimple R.pair.reductive)
    (Hom.group (GK.intertwiner q S.joint_eq.symm L.joint_eq.symm)) hq

/-- The joint actions are already specified. Reductivity supplies the
compact splitting, and joint simplicity supplies finite generation. -/
theorem harishChandra_of_simple_subquotient
    (hL : L.IsIrreducible) (hsub : Representations.IsSubquotient L M)
    (hfinite : FiniteTypeMultiplicities M.coaction) : L.IsHarishChandra :=
  (L.isHC_iff_of_simple hL).mpr (admissible_of_subquotient R.linearReductivity hsub hfinite)

end ClassicalFPP.Representations
