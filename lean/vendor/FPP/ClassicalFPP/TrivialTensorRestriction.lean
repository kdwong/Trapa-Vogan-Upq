import ClassicalFPP.PairTensorCoinvariantAdjunction

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

section CompactRestriction

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hB : AlgebraicPointsSeparate B)

variable (hC : AlgebraicPointsSeparate C) (T : Representations.{u} P)

private def composeRestriction {D E F : Type*} [Category D] [Category E] [Category F]
    (L : D ⥤ E) (L' : D ⥤ F) (R : E ⥤ F) (G : E ⥤ E) (G' : F ⥤ F)
    (e : L ⋙ R ≅ L') (f : G ⋙ R ≅ R ⋙ G') :
    (L ⋙ G) ⋙ R ≅ L' ⋙ G' :=
  Functor.associator L G R ≪≫ Functor.isoWhiskerLeft L f ≪≫
    (Functor.associator L R G').symm ≪≫ Functor.isoWhiskerRight e G'

/-- Compact restriction of a tensor with a trivial coefficient is the tensor of
the restricted module with the same trivial coefficient. -/
def restrictCompactTrivialTensorIso :
    (trivialCoefficientsFunctor P ⋙ tensorRight T hC) ⋙ restrictCompactFunctor r ≅
      trivialCoefficientsFunctor Q ⋙ tensorRight (restrictCompact r T) hB :=
  composeRestriction (trivialCoefficientsFunctor P) (trivialCoefficientsFunctor Q)
    (restrictCompactFunctor r) (tensorRight T hC) (tensorRight (restrictCompact r T) hB)
    (restrictCompactTrivialNatIso r hB) (restrictCompactTensorIso r hC hB T)

private theorem composeRestriction_factor {D E F : Type*} [Category D] [Category E] [Category F]
    (L : D ⥤ E) (L' : D ⥤ F) (R : E ⥤ F) (G H : E ⥤ E) (G' H' : F ⥤ F)
    (e : L ⋙ R ≅ L') (f : G ⋙ R ≅ R ⋙ G') (k : H ⋙ R ≅ R ⋙ H')
    (a : G ⟶ H) (b : G' ⟶ H')
    (h : ∀ X, R.map (a.app X) ≫ k.hom.app X = f.hom.app X ≫ b.app (R.obj X)) (W : D) :
    R.map (a.app (L.obj W)) ≫ (composeRestriction L L' R H H' e k).hom.app W =
      (composeRestriction L L' R G G' e f).hom.app W ≫ b.app (L'.obj W) := by
  have h₀ : (composeRestriction L L' R H H' e k).hom.app W =
      k.hom.app (L.obj W) ≫ H'.map (e.hom.app W) := by simp [composeRestriction]
  have h₁ : (composeRestriction L L' R G G' e f).hom.app W =
      f.hom.app (L.obj W) ≫ G'.map (e.hom.app W) := by simp [composeRestriction]
  rw [h₀, h₁, ← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg (f.hom.app (L.obj W) ≫ ·) (b.naturality (e.hom.app W)).symm

private theorem restrictCompactTensor_factor {T' : Representations.{u} P} (a : T ⟶ T')
    (X : Representations.{u} P) :
    (restrictCompactFunctor r).map (tensorRightFactorMap hC X a) ≫
        (restrictCompactTensorIso r hC hB T').hom.app X =
      (restrictCompactTensorIso r hC hB T).hom.app X ≫
        tensorRightFactorMap hB (restrictCompact r X) ((restrictCompactFunctor r).map a) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v t
  rfl

/-- The trivial-tensor restriction comparison commutes with maps in the tensor factor. -/
theorem restrictCompactTrivialTensorIso_factor {T' : Representations.{u} P} (a : T ⟶ T')
    (W : ModuleCat.{u} ℂ) :
    (restrictCompactFunctor r).map (tensorRightFactorMap hC (trivialCoefficients P W) a) ≫
        (restrictCompactTrivialTensorIso r hB hC T').hom.app W =
      (restrictCompactTrivialTensorIso r hB hC T).hom.app W ≫
        tensorRightFactorMap hB (trivialCoefficients Q W) ((restrictCompactFunctor r).map a) :=
  composeRestriction_factor (trivialCoefficientsFunctor P) (trivialCoefficientsFunctor Q)
    (restrictCompactFunctor r) (tensorRight T hC) (tensorRight T' hC)
    (tensorRight (restrictCompact r T) hB) (tensorRight (restrictCompact r T') hB)
    (restrictCompactTrivialNatIso r hB) (restrictCompactTensorIso r hC hB T)
    (restrictCompactTensorIso r hC hB T') (tensorRightFactorNatTrans hC a)
    (tensorRightFactorNatTrans hB ((restrictCompactFunctor r).map a))
    (restrictCompactTensor_factor r hB hC T a) W

end CompactRestriction

end ClassicalFPP.Representations
