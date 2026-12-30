import ClassicalFPP.PairHeckeAction
import ClassicalFPP.PairTrivialCoefficients

noncomputable section

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Y : Representations.{u} P)

local notation "e" => fun t : Finset ι ↦
  tensorQuotient D hD hDfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)
local notation "π" => action D hD hDfin hP

/-- A compact local identity can be chosen uniformly on the joint module. -/
abbrev HasCommonCompactUnit : Prop :=
  ∃ s : Finset ι, ∀ y : Y.V, π Y (e s) y = y

/-- One compact local identity fixes every vector in a finite-dimensional joint module. -/
theorem hasCommonCompactUnit_of_finiteDimensional [FiniteDimensional ℂ Y.V] :
    HasCommonCompactUnit D hD hDfin hP Y := by
  classical
  let b := Module.finBasis ℂ Y.V
  choose t ht using fun i ↦ exists_localUnit_pairAction D hD hDfin hP Y (b i)
  let s := Finset.univ.biUnion t
  refine ⟨s, LinearMap.congr_fun (show π Y (e s) = LinearMap.id from b.ext fun i ↦ ?_)⟩
  exact ht i s (fun i' hi' ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi'⟩)

variable (hC : AlgebraicPointsSeparate C) (T : Representations.{u} P) (W : ModuleCat.{u} ℂ)

local notation "Z" => tensorProduct (trivialCoefficients P W) T hC

/-- Tensoring by an arbitrary trivial module preserves a common compact local identity. -/
theorem hasCommonCompactUnit_trivialTensor (hT : HasCommonCompactUnit D hD hDfin hP T) :
    HasCommonCompactUnit D hD hDfin hP Z := by
  obtain ⟨s, hs⟩ := hT
  have h : π Z (e s) = LinearMap.id := by
    apply TensorProduct.ext'
    intro w t
    let j := trivialCoefficientTensorInsertion P hC T W w
    change π Z (e s) (linearMap j t) = linearMap j t
    have q := action_intertwines D hD hDfin hP T (linearMap j) (morphism_intertwines j) (e s) t
    exact q.symm.trans (congrArg (linearMap j) (hs t))
  exact ⟨s, DFunLike.congr_fun h⟩

end ClassicalFPP.PairHecke
