import AlgebraicFPP.Symplectic.Restriction
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple
import ClassicalFPP.SectionFourOriginalDefiningPair
import ClassicalFPP.SectionFourCompactLeviComplexification
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.PairRestrictedDualRestriction

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "A" => ℂ ⊗[ℝ] K
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

/-- The original ambient symplectic Lie algebra with its actual compact Levi group. -/
def originalCompactLeviAmbientPair : GKCoordinates B g where
  inclusion := (originalSymplecticCartanPair r).inclusion.comp
    (coordinateTangentMap (compactLeviComplexRestriction r c))
  adjoint := letI := compactOriginalAdjoint r
    Corestrict (M := g) (compactLeviComplexRestriction r c).toCoalgHom

def originalCompactLeviRestriction : GKCoordinates.CompactRestriction
    (originalSymplecticCartanPair r).pairCoordinates (originalCompactLeviAmbientPair r c) where
  coordinate := compactLeviComplexRestriction r c
  tangent := coordinateTangentMap (compactLeviComplexRestriction r c)
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional (compactLeviComplexRestriction r c) D).symm
  adjoint_eq := rfl

local instance : IsKilling ℂ g := Langlands.RealCoveringGroups.isKilling_complexification

/-- The restriction to the centralizer of a grading retains the ambient Lie algebra. -/
instance (priority := 100) originalCompactLeviAmbientPresentation :
    (originalCompactLeviAmbientPair r c).Presentation := by
  letI := compactLeviComplexCoordinate_finiteType r c
  exact ABPTV.compactRestrictionPresentation
    (P := originalSymplecticCartanPair r) (originalCompactLeviRestriction r c)
    (compactLeviComplexRestriction_surjective r c) (compactLevi_isLinearlyReductive_algebraic r c)

/-- The original defining representation restricted to the original compact Levi. -/
def originalCompactLeviDefiningGKModule : Representations (originalCompactLeviAmbientPair r c) :=
  Representations.restrictCompact (originalCompactLeviRestriction r c)
    (originalSymplecticDefiningGKModule r)

instance originalCompactLeviDefiningGKModule_finite :
    FiniteDimensional ℂ (originalCompactLeviDefiningGKModule r c).V :=
  inferInstanceAs (FiniteDimensional ℂ (Idx → ℂ))

theorem originalCompactLeviDefiningGKModule_action (X : g) :
    LinearMap.toMatrixAlgEquiv' ((originalCompactLeviDefiningGKModule r c).action X) =
      (symplecticComplexification X).val :=
  originalSymplecticDefiningGKModule_action r X

private theorem restricted_matrix {C B₁ g₁ ι : Type} [CommRing C] [HopfAlgebra ℂ C]
    [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing g₁] [LieAlgebra ℂ g₁]
    {P : GKCoordinates C g₁} [P.Presentation] {Q : GKCoordinates B₁ g₁} [Q.Presentation]
    (j : GKCoordinates.CompactRestriction P Q) (X : Representations.{0} P)
    (T : Module.End ℂ X.V → Matrix ι ι ℂ) (M : Matrix ι ι C) (N : Matrix ι ι B₁)
    (hm : ∀ u : C →ₐ[ℂ] ℂ, T (atPoint u X.coaction) = M.map u)
    (hn : N = M.map j.coordinate.toAlgHom) (f : B₁ →ₐ[ℂ] ℂ) :
    T (atPoint f (Representations.restrictCompact j X).coaction) = N.map f := by
  have he := LinearMap.ext (Representations.restrictCompact_atPoint j X f)
  refine (congrArg T he).trans ((hm _).trans ?_)
  rw [hn,Matrix.map_map]
  rfl

theorem originalCompactLeviDefiningGKModule_compact (f : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (originalCompactLeviDefiningGKModule r c).coaction) =
      (compactLeviComplexDefiningMatrix r c).map f :=
  restricted_matrix (originalCompactLeviRestriction r c) (originalSymplecticDefiningGKModule r)
    (fun E ↦ LinearMap.toMatrixAlgEquiv' E) (compactComplexDefiningMatrix r)
    (compactLeviComplexDefiningMatrix r c) (originalSymplecticDefiningGKModule_compact r)
    (compactLeviComplexDefiningMatrix_restriction r c) f

end ClassicalFPP.SectionFour
