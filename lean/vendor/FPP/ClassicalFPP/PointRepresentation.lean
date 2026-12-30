import ClassicalFPP.RationalFiniteDual
import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

noncomputable section

open WithConv
open scoped MonoidAlgebra

namespace ClassicalFPP.RationalComodule

variable {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

/-- The representation of the complex points associated to a rational representation. -/
def pointRepresentation (c : TauCeti.Comodule ℂ B V) : Representation ℂ Points V where
  toFun p := atPoint p.ofConv c
  map_one' := LinearMap.ext fun v ↦ atPoint_convOne c v
  map_mul' p q := LinearMap.ext fun v ↦ atPoint_convMul c p q v

/-- Algebraic points detect rational intertwining maps. -/
def pointHomEquiv (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) :
    letI := c
    letI := d
    TauCeti.Comodule.Hom ℂ B U V ≃ₗ[ℂ]
      (pointRepresentation c).IntertwiningMap (pointRepresentation d) := by
  letI := c
  letI := d
  exact
    { toFun := fun f ↦ ⟨f.toLinearMap, fun p ↦ LinearMap.ext fun v ↦
        (atPoint_natural p.ofConv f.toLinearMap f.map_coact v).symm⟩
      invFun := fun f ↦ ⟨f.toLinearMap, colinear_of_algebraicPoints hB f.toLinearMap
        (fun p v ↦ f.isIntertwining _ _ (toConv p) v)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem pointRepresentation_irreducible (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V) [Nontrivial V]
    (hs : letI := c
      ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤) :
    Representation.IsIrreducible (pointRepresentation c) := by
  let := c
  let : Nontrivial (Subrepresentation (pointRepresentation c)) :=
    ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
  refine ⟨?_⟩
  intro S
  let R := subcomoduleOfAlgebraicPoints hB c S.toSubmodule
    (fun p _ hv ↦ S.apply_mem_toSubmodule (toConv p) hv)
  rcases hs R with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg TauCeti.Subcomodule.toSubmodule h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg TauCeti.Subcomodule.toSubmodule h))

/-- Rational subrepresentations are exactly the subspaces invariant under all complex points. -/
def pointSubrepresentationOrderIso (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V) :
    letI := c
    TauCeti.Subcomodule ℂ B V ≃o Subrepresentation (pointRepresentation c) := by
  letI := c
  exact
    { toFun := fun S ↦ ⟨S.toSubmodule, fun p _ hv ↦
        S.rid_lTensor_coact_mem p.ofConv.toLinearMap hv⟩
      invFun := fun S ↦ subcomoduleOfAlgebraicPoints hB c S.toSubmodule
        (fun p _ hv ↦ S.apply_mem_toSubmodule (toConv p) hv)
      left_inv := fun S ↦ TauCeti.Subcomodule.ext fun _ ↦ Iff.rfl
      right_inv := fun S ↦ Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }

/-- Every simple subrepresentation of the complex points of a rational representation is finite. -/
theorem point_simpleSubmodule_finite (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V)
    (S : Submodule ℂ[Points] (pointRepresentation c).asModule)
    [IsSimpleModule ℂ[Points] S] :
    Module.Finite ℂ (Subrepresentation.ofSubmodule' S).toSubmodule := by
  let := c
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := pointRepresentation c)
  let E := pointSubrepresentationOrderIso hB c
  have hS : IsAtom S := isSimpleModule_iff_isAtom.mp inferInstance
  have hpoint : IsAtom (e.symm S) := (e.symm.isAtom_iff S).mpr hS
  have hrat : IsAtom (E.symm (e.symm S)) := (E.symm.isAtom_iff _).mpr hpoint
  exact TauCeti.Subcomodule.finite_of_isAtom hrat

/-- Schur's lemma for a finite-dimensional simple rational representation over the complex numbers. -/
theorem simple_endomorphism_scalar [FiniteDimensional ℂ V]
    (hB : AlgebraicPointsSeparate B) (c : TauCeti.Comodule ℂ B V)
    (hs : letI := c
      Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤) :
    letI := c
    ∀ f : TauCeti.Comodule.Hom ℂ B V V,
      ∃ a : ℂ, f.toLinearMap = a • LinearMap.id := by
  let := c
  let := hs.1
  let δ := pointRepresentation c
  let : Representation.IsIrreducible δ := pointRepresentation_irreducible hB c hs.2
  intro f
  obtain ⟨a, ha⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := δ)).2
      (pointHomEquiv hB c c f)
  refine ⟨a, LinearMap.ext fun v ↦ ?_⟩
  have hv := DFunLike.congr_fun ha v
  simpa [pointHomEquiv, Algebra.algebraMap_eq_smul_one] using hv.symm

end ClassicalFPP.RationalComodule
