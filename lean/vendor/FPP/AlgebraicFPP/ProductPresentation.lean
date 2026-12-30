import Mathlib.RingTheory.FiniteStability
import AlgebraicFPP.PresentationOfEquiv
import AlgebraicFPP.ProductReductivity
import SharedGK.Modules.GroupCoactions
import ClassicalFPP.ProductCoordinateTangentEquiv
import ClassicalFPP.PairCoordinateTransport

/-! The algebraic Harish–Chandra pair of a direct product. -/
noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option Elab.async false

namespace ClassicalFPP

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (Q : GKCoordinates (ℂ ⊗[ℝ] B) h)

local notation "Cprod" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "R" => productPairCoordinates P Q
local notation "i" => productCoordinateInl A B
local notation "j" => productCoordinateInr A B

private theorem evaluated_product
    {D V W : Type*} [CommRing D] [Bialgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ D V) (d : TauCeti.Comodule ℂ D W)
    (k : D →ₐ[ℂ] ℂ) (z : V × W) :
    atPoint k (product c d) z = (atPoint k c z.1, atPoint k d z.2) := by
  let _ := c
  let _ := d
  let _ := product c d
  apply Prod.ext
  · exact (atPoint_natural k (productFst c d).toLinearMap (productFst c d).map_coact z).symm
  · exact (atPoint_natural k (productSnd c d).toLinearMap (productSnd c d).map_coact z).symm

/-- The adjoint action of a product point acts componentwise. -/
theorem product_adjoint_atPoint (k : Cprod →ₐ[ℂ] ℂ) (z : g × h) :
    atPoint (B := Cprod) k (R).adjoint z =
      (atPoint (B := ℂ ⊗[ℝ] A) (k.comp (i).toAlgHom) P.adjoint z.1,
        atPoint (B := ℂ ⊗[ℝ] B) (k.comp (j).toAlgHom) Q.adjoint z.2) := by
  let c : TauCeti.Comodule ℂ Cprod g :=
    corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := Cprod) (i).toCoalgHom P.adjoint
  let d : TauCeti.Comodule ℂ Cprod h :=
    corestrictRationalComodule (C := ℂ ⊗[ℝ] B) (D := Cprod) (j).toCoalgHom Q.adjoint
  have hl := SectionFour.pairCoordinate_corestrict_atPoint
    (B := ℂ ⊗[ℝ] A) (C := Cprod) (i) P.adjoint k z.1
  have hr := SectionFour.pairCoordinate_corestrict_atPoint
    (B := ℂ ⊗[ℝ] B) (C := Cprod) (j) Q.adjoint k z.2
  change atPoint (B := Cprod) k (product (A := Cprod) c d) z = _
  rw [evaluated_product (D := Cprod) c d k z]
  exact Prod.ext hl hr

namespace ABPTV

/-- The tensor product of isomorphisms of coordinate Hopf algebras. -/
def tensorBialgEquiv {D E F G : Type*} [CommRing D] [CommRing E] [CommRing F] [CommRing G]
    [HopfAlgebra ℂ D] [HopfAlgebra ℂ E] [HopfAlgebra ℂ F] [HopfAlgebra ℂ G]
    (e : D ≃ₐc[ℂ] E) (f : F ≃ₐc[ℂ] G) :
    (D ⊗[ℂ] F) ≃ₐc[ℂ] (E ⊗[ℂ] G) :=
  BialgEquiv.ofBijective (Bialgebra.TensorProduct.map e.toBialgHom f.toBialgHom)
    (Algebra.TensorProduct.congr e.toAlgEquiv f.toAlgEquiv).bijective

private theorem component_equivariant {C D l : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [LieRing l] [LieAlgebra ℂ l] {T : GKCoordinates C l} (W : T.Presentation)
    (f : C →ₐc[ℂ] D) (hD : AlgebraicPointsSeparate D)
    (p : WithConv (D →ₐ[ℂ] ℂ)) (x : AlgebraicGroupLieAlgebra ℂ D) :
    atPoint (p.ofConv.comp f.toAlgHom) T.adjoint (T.inclusion (coordinateTangentMap f x)) =
      T.inclusion (coordinateTangentMap f (conjugateTangent p x)) :=
  (W.equivariance (pointPullback f p) (coordinateTangentMap f x)).trans
    (congrArg T.inclusion (conjugate_tangent_map f hD p x).symm)

variable [U : P.Presentation] [V : Q.Presentation]

set_option maxHeartbeats 325000 in
private theorem product_equivariant (hs : AlgebraicPointsSeparate Cprod)
    (p : WithConv (Cprod →ₐ[ℂ] ℂ)) (x : AlgebraicGroupLieAlgebra ℂ Cprod) :
    atPoint (B := Cprod) p.ofConv (R).adjoint ((R).inclusion x) =
      (R).inclusion (conjugateTangent (B := Cprod) p x) := by
  have h₁ := component_equivariant (C := ℂ ⊗[ℝ] A) (D := Cprod)
    (l := g) (T := P) U (productCoordinateInl A B) hs p x
  have h₂ := component_equivariant (C := ℂ ⊗[ℝ] B) (D := Cprod)
    (l := h) (T := Q) V (productCoordinateInr A B) hs p x
  have eq := product_adjoint_atPoint P Q p.ofConv ((R).inclusion x)
  exact eq.trans (congrArg₂ Prod.mk h₁ h₂)

set_option maxHeartbeats 320000 in
private theorem product_inclusion_injective : Function.Injective (R).inclusion := by
  intro x y hxy
  apply (productCoordinateTangentEquiv A B).injective
  exact Prod.ext (U.injective (congrArg Prod.fst hxy)) (V.injective (congrArg Prod.snd hxy))

/-- The product of two algebraic Harish–Chandra pairs. Its compact group is
the group of complex points of the tensor product of the coordinate rings. -/
instance productPresentation : (productPairCoordinates P Q).Presentation := by
  letI := U.pair.finite
  letI := V.pair.finite
  letI := U.pair.group.finiteType
  letI := V.pair.group.finiteType
  let D := U.pair.group.Coord ⊗[ℂ] V.pair.group.Coord
  letI : Algebra.FiniteType ℂ D := Algebra.FiniteType.trans U.pair.group.finiteType
    (inferInstanceAs (Algebra.FiniteType U.pair.group.Coord
      (U.pair.group.Coord ⊗[ℂ] V.pair.group.Coord)))
  let e : Cprod ≃ₐc[ℂ] D :=
    (productCoordinateTensorBialgEquiv A B).symm.trans (tensorBialgEquiv U.coord V.coord)
  have hs : AlgebraicPointsSeparate D := fun _ _ h₀ ↦
    (affine D).separates fun p ↦ h₀ p.ofConv
  have hs' : AlgebraicPointsSeparate Cprod := by
    intro a b h₀
    exact e.injective (hs _ _ fun p ↦ h₀ (p.comp e.toAlgEquiv.toAlgHom))
  have hr : IsLinearlyReductive.{0} D :=
    tensor_reductive (canonicalPresentation U.pair).separates
      (canonicalPresentation V.pair).separates hs
      (canonicalPresentation U.pair).linearReductivity
      (canonicalPresentation V.pair).linearReductivity
  refine presentationOfEquiv (A := Cprod) (B := D) (g := g × h)
    (productPairCoordinates P Q) e hr ?_ ?_ ?_ ?_
  · exact product_inclusion_injective P Q
  · exact productPairCoordinates_preservesBracket P Q U.preservesBracket V.preservesBracket
  · intro t z
    exact productPairCoordinates_differential_of_factors P Q
      U.adjoint_differential V.adjoint_differential t z
  · exact product_equivariant P Q hs'

end ABPTV
end ClassicalFPP
