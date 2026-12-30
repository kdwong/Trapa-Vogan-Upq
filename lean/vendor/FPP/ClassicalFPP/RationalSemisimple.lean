import SharedGK.Modules.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic
import ClassicalFPP.PointRepresentation
import SharedGK.Subquotients.Multiplicities
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Algebra.DirectSum.Module

noncomputable section

open WithConv
open scoped MonoidAlgebra

namespace ClassicalFPP.RationalComodule

universe u

variable {B : Type*} {V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

/-- Finite-dimensional rational representations of a linearly reductive group are semisimple. -/
theorem finite_pointRepresentation_semisimple [FiniteDimensional ℂ V]
    (hB : AlgebraicPointsSeparate B) (hred : IsLinearlyReductive.{u} B)
    (c : TauCeti.Comodule ℂ B V) :
    Representation.IsSemisimpleRepresentation (pointRepresentation c) := by
  let := c
  refine ⟨fun S ↦ ?_⟩
  let R := subcomoduleOfAlgebraicPoints hB c S.toSubmodule
    (fun p _ hv ↦ S.apply_mem_toSubmodule (toConv p) hv)
  let qCoaction : TauCeti.Comodule ℂ B (V ⧸ R.carrier) := quotient R
  let q := quotientMap R
  obtain ⟨s, hs⟩ := @hred V (V ⧸ R.carrier) _ _ _ _ c qCoaction _ q
    R.carrier.mkQ_surjective
  let f := pointHomEquiv hB (quotient R) c s
  let C := f.range
  have hq (v : V) : q v = 0 ↔ v ∈ S.toSubmodule :=
    Submodule.Quotient.mk_eq_zero R.carrier
  have hi : S.toSubmodule ⊓ C.toSubmodule = ⊥ := by
    apply eq_bot_iff.mpr
    rintro v ⟨hv, ⟨w, hw⟩⟩
    change s w = v at hw
    have hw0 : w = 0 := (hs w).symm.trans ((congrArg q hw).trans ((hq v).mpr hv))
    change s.toLinearMap w = v at hw
    rw [hw0, map_zero] at hw
    exact hw.symm
  have ht : S.toSubmodule ⊔ C.toSubmodule = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    refine Submodule.mem_sup.mpr ⟨v - s (q v), ?_, s (q v), ⟨q v, rfl⟩, sub_add_cancel _ _⟩
    apply (hq _).mp
    change q.toLinearMap (v - s (q v)) = 0
    rw [map_sub]
    change q v - q (s (q v)) = 0
    rw [hs, sub_self]
  exact ⟨C, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hi),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective ht)⟩

/-- Every rational representation of a linearly reductive group is semisimple,
including representations of infinite dimension. -/
theorem pointRepresentation_semisimple
    (hB : AlgebraicPointsSeparate B) (hred : IsLinearlyReductive.{u} B)
    (c : TauCeti.Comodule ℂ B V) :
    Representation.IsSemisimpleRepresentation (pointRepresentation c) := by
  let := c
  let ρ := pointRepresentation c
  let Points := WithConv (B →ₐ[ℂ] ℂ)
  let 𝒮 := {S : TauCeti.Subcomodule ℂ B V // Module.Finite ℂ S.toSubmodule}
  let f (S : 𝒮) := Representation.IntertwiningMap.equivLinearMapAsModule
    (pointRepresentation S.val.instComodule) ρ
    (pointHomEquiv hB S.val.instComodule c S.val.subtype)
  let p (S : 𝒮) : Submodule ℂ[Points] ρ.asModule := LinearMap.range (f S)
  have hp (S : 𝒮) : IsSemisimpleModule ℂ[Points] (p S) := by
    let : Module.Finite ℂ S.val := S.property
    have hS := finite_pointRepresentation_semisimple hB hred S.val.instComodule
    let : IsSemisimpleModule ℂ[Points] (pointRepresentation S.val.instComodule).asModule :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hS
    exact IsSemisimpleModule.range (f S)
  have hspan : (⨆ S : 𝒮, p S) = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨S, hS, hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
      (R := ℂ) (C := B) (ρ.asModuleEquiv v)
    refine (le_iSup p ⟨S, hS⟩) ?_
    refine ⟨(pointRepresentation S.instComodule).asModuleEquiv.symm ⟨_, hv⟩, ?_⟩
    exact ρ.asModuleEquiv.symm_apply_apply v
  apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  exact isSemisimpleModule_of_isSemisimpleModule_submodule' hp hspan

/-- Complete reducibility is preserved on any separating group of algebraic points. -/
theorem restriction_semisimple {K : Type*} [Group K]
    (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hred : IsLinearlyReductive.{u} B) (c : TauCeti.Comodule ℂ B V) :
    Representation.IsSemisimpleRepresentation ((pointRepresentation c).comp ε) := by
  have hB : AlgebraicPointsSeparate B := fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  let E := (pointSubrepresentationOrderIso hB c).symm.trans
    (restrictionSubrepresentationOrderIso ε hε c)
  exact (OrderIso.complementedLattice_iff E).mp (pointRepresentation_semisimple hB hred c)

/-- The full isotypic components form an internal algebraic direct sum. -/
theorem point_isotypic_decomposition
    (hB : AlgebraicPointsSeparate B) (hred : IsLinearlyReductive.{u} B)
    (c : TauCeti.Comodule ℂ B V) :
    let ρ := pointRepresentation c
    let R := ℂ[WithConv (B →ₐ[ℂ] ℂ)]
    DirectSum.IsInternal (fun S : isotypicComponents R ρ.asModule ↦ S.val) := by
  classical
  let ρ := pointRepresentation c
  let R := ℂ[WithConv (B →ₐ[ℂ] ℂ)]
  let : IsSemisimpleModule R ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (pointRepresentation_semisimple hB hred c)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents R ρ.asModule))
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents R ρ.asModule))

end ClassicalFPP.RationalComodule
