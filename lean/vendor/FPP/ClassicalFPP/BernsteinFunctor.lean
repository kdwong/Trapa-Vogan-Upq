import ClassicalFPP.BernsteinCompact
import ClassicalFPP.PairCategory

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "IndObj" => bernsteinGKModule D hD hDfin S hS hSfin r hP hQ
local notation "IndMap" => bernsteinMap D hD hDfin S hS hSfin r hP hQ

/-- The Bernstein functor between the categories of algebraic joint modules. -/
def bernsteinFunctor : Representations.{u} Q ⥤ Representations.{u} P where
  obj X := IndObj X
  map {X _Y} f := Representations.ofMap
    (IndMap X (Representations.linearMap f) (Representations.morphism_intertwines f))
    (bernsteinMap_pairIntertwines D hD hDfin S hS hSfin r hP hQ X _ _)
  map_id X := Representations.hom_ext (bernsteinMap_id D hD hDfin S hS hSfin r hP hQ X (Representations.intertwines_id X))
  map_comp {X _Y _Z} f k := Representations.hom_ext (bernsteinMap_comp D hD hDfin S hS hSfin r hP hQ X
    (Representations.linearMap f) (Representations.morphism_intertwines f)
    (Representations.linearMap k) (Representations.morphism_intertwines k)
    (Representations.morphism_intertwines (f ≫ k)))

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ

instance bernsteinFunctor_additive : (Ind).Additive where
  map_add := by
    intro X Y f k
    apply Representations.hom_ext
    let A := action S hS hSfin hQ X
    let L : algebra S hS hSfin Q hQ →ₗ[ℂ] Module.End ℂ X.V :=
      { toFun := A, map_add' := map_add A, map_smul' := map_smul A }
    refine BalancedTensor.hom_ext (restrictionRightLinear D hD hDfin S hS hSfin r hP hQ) L
      (f := Representations.linearMap ((Ind).map (f + k)))
      (g := Representations.linearMap ((Ind).map f + (Ind).map k)) ?_
    intro a x
    let m := bernsteinTmul D hD hDfin S hS hSfin r hP hQ Y a
    change m (Representations.linearMap f x + Representations.linearMap k x) =
      m (Representations.linearMap f x) + m (Representations.linearMap k x)
    simp only [m, bernsteinTmul, BalancedTensor.mk, TensorProduct.tmul_add, map_add]


end ClassicalFPP.PairHecke
