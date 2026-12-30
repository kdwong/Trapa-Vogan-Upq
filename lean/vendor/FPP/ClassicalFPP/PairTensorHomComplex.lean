import ClassicalFPP.PairTensorCoherence
import ClassicalFPP.ResolutionExt

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (K : ChainComplex (Representations.{u} P) ℕ) (V : Representations.{u} P)

/-- Tensor–Hom transposition in every degree identifies the two equivariant Hom complexes. -/
def tensorHomCochainIso :
    ChainComplex.linearYonedaObj
      (((tensorRight T hB).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) ℂ V ≅
      K.linearYonedaObj ℂ ((tensorRight (finiteDualModule hB T) hB).obj V) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (tensorDualHomLinearEquiv hB T (K.X n) V).toModuleIso) ?_
  intro i j _
  rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact (tensorDualHomLinearEquiv_precomp hB T (K.d j i) f).symm

end ClassicalFPP.Representations
