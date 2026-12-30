import LanglandsLean.RepresentationTheory.HarishChandra.Modules.AdmissibleCommutant
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.PairCategory
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.CompactTypeExistence
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.CompactType

variable {A₀ V W : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Rational maps preserve full isotypic spaces. -/
theorem map_isotypic_le (τ : CompactType A₀)
    (c : RationalRepresentation A₀ V) (d : RationalRepresentation A₀ W)
    (f : letI := c; letI := d; TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V W) :
    (τ.isotypic c).map f.toLinearMap ≤ τ.isotypic d := by
  let := τ.action
  let := c
  let := d
  apply Submodule.map_le_iff_le_comap.mpr
  change (⨆ g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V,
    LinearMap.range g.toLinearMap) ≤ (τ.isotypic d).comap f.toLinearMap
  refine iSup_le fun g ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact (le_iSup (fun g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) W ↦
    LinearMap.range g.toLinearMap) (f.comp g)) ⟨v, rfl⟩

end ClassicalFPP.CompactType

namespace ClassicalFPP.Representations

open Langlands.HarishChandra Langlands.RealCoveringGroups

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X : Representations.{u} P}

/-- Irreducibility for the two actions is irreducibility for the words in their generators. -/
theorem IsIrreducible.joint (h : X.IsIrreducible) : X.obj.ρ.IsIrreducible := by
  have : Nontrivial X.V := h.1
  have : Nontrivial (Subrepresentation X.obj.ρ) :=
    ⟨⟨⊥, ⊤, fun e ↦ (bot_ne_top : (⊥ : Submodule ℂ X.V) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩⟩
  have hs := (isSimpleModule_jointActionModule_iff X.compactAction X.lieAction).mp
    ((Representations.simple_iff X).mp h)
  constructor
  intro S
  exact (hs S.toSubmodule
    (fun k _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv)
    (fun Z _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inr Z)) hv)).imp
      (fun e ↦ Subrepresentation.toSubmodule_injective e)
      (fun e ↦ Subrepresentation.toSubmodule_injective e)

/-- Schur's lemma in the fixed coordinates. Only finite compact multiplicities
are needed in addition to irreducibility. -/
theorem IsIrreducible.scalar (h : X.IsIrreducible)
    (ha : R.pair.group.FiniteMultiplicities X.compactAction) (f : X ⟶ X) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  have := h.joint
  obtain ⟨a, he⟩ := scalar_of_admissible R.pair.reductive X.isGK.1 ha (π := X.obj.ρ)
    (fun k ↦ ⟨FreeMonoid.of (.inl k), rfl⟩) f.hom.hom
  exact ⟨a, LinearMap.ext he⟩

end ClassicalFPP.Representations
