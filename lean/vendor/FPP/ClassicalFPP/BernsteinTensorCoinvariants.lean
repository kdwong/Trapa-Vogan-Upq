import ClassicalFPP.TrivialTensorRestriction
import ClassicalFPP.BernsteinCommonHom
import ClassicalFPP.BernsteinCommonAdjunction
import ClassicalFPP.BernsteinCompactIncoming
import ClassicalFPP.PairCompactLocalUnit
import ClassicalFPP.PairTensorCoinvariantAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule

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
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "G" => tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P
local notation "R" => trivialCoefficientsFunctor P ⋙ tensorRight T hC
local notation "Res" => restrictCompactFunctor r

private def bernsteinTensorCoinvariantAdjunction : Ind ⋙ G ⊣ R ⋙ Res := by
  let hT := hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T
  let hW (W : ModuleCat.{u} ℂ) := hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T W hT
  exact bernsteinCommonAdjunction D hD hDfin S hS hSfin r hP hQ
    (tensorCoinvariantAdjunction hC T) hW

/-- Coinvariants of Bernstein induction tensored with a finite-dimensional contragredient
are the coinvariants of the inducing module tensored with the restricted contragredient. -/
def bernsteinTensorCoinvariantIso :
    letI : FiniteDimensional ℂ (restrictCompact r T).V :=
      inferInstanceAs (FiniteDimensional ℂ T.V)
    Ind ⋙ G ≅ tensorRight (finiteDualModule hB (restrictCompact r T)) hB ⋙ coinvariantFunctor Q := by
  letI : FiniteDimensional ℂ (restrictCompact r T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  exact ((bernsteinTensorCoinvariantAdjunction D hD hDfin S hS hSfin r hP hQ hC T).ofNatIsoRight
    (restrictCompactTrivialTensorIso r hB hC T)).leftAdjointUniq
    (tensorCoinvariantAdjunction hB (restrictCompact r T))


private theorem leftAdjointUniq_homEquiv_comp {A B : Type*} [Category* A] [Category* B]
    {F₀ F₁ : A ⥤ B} {G₀ : B ⥤ A} (d₀ : F₀ ⊣ G₀) (d₁ : F₁ ⊣ G₀)
    (X : A) (W : B) (g : F₁.obj X ⟶ W) :
    d₀.homEquiv X W ((d₀.leftAdjointUniq d₁).hom.app X ≫ g) = d₁.homEquiv X W g := by
  rw [d₀.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
/-- The transfer of tensor coinvariants induces ordinary Bernstein reciprocity. -/
theorem bernsteinTensorCoinvariantIso_reciprocity
    (X : Representations.{u} Q) (W : ModuleCat.{u} ℂ) :
    letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
    let hY := hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T W
      (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T)
    ∀ f : (tensorRight (finiteDualModule hB (restrictCompact r T)) hB ⋙ coinvariantFunctor Q).obj X ⟶ W,
      bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ ((R).obj W) hY X
          ((tensorCoinvariantAdjunction hC T).homEquiv ((Ind).obj X) W
            ((bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T).hom.app X ≫ f)) ≫
          (restrictCompactTrivialTensorIso r hB hC T).hom.app W =
        (tensorCoinvariantAdjunction hB (restrictCompact r T)).homEquiv X W f := by
  letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  intro hY f
  let A := (bernsteinTensorCoinvariantAdjunction D hD hDfin S hS hSfin r hP hQ hC T).ofNatIsoRight
    (restrictCompactTrivialTensorIso r hB hC T)
  let B := tensorCoinvariantAdjunction hB (restrictCompact r T)
  have h := leftAdjointUniq_homEquiv_comp A B X W f
  dsimp only [A] at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  simp only [bernsteinTensorCoinvariantAdjunction, bernsteinCommonAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv] at h
  exact h

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transfer of Bernstein coinvariants commutes with precomposition in the compact type. -/
theorem bernsteinTensorCoinvariantIso_precomp {T' : Representations.{u} P}
    [FiniteDimensional ℂ T'.V] (a : T ⟶ T') :
    let _ : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
    let _ : FiniteDimensional ℂ (restrictCompact r T').V := inferInstanceAs (FiniteDimensional ℂ T'.V)
    Functor.whiskerLeft (Ind) (compactCoinvariantPrecomp hC a) ≫
        (bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T).hom =
      (bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T').hom ≫
        compactCoinvariantPrecomp hB (U := restrictCompact r T) (U' := restrictCompact r T') ((Res).map a) := by
  let _ : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let _ : FiniteDimensional ℂ (restrictCompact r T').V := inferInstanceAs (FiniteDimensional ℂ T'.V)
  apply NatTrans.ext
  funext X
  let T₀ := restrictCompact r T
  let T₁ := restrictCompact r T'
  let a₀ : T₀ ⟶ T₁ := (Res).map a
  let c₀ := restrictCompactTrivialTensorIso r hB hC T
  let c₁ := restrictCompactTrivialTensorIso r hB hC T'
  let A₀ := (bernsteinTensorCoinvariantAdjunction D hD hDfin S hS hSfin r hP hQ hC T).ofNatIsoRight c₀
  let A₁ := (bernsteinTensorCoinvariantAdjunction D hD hDfin S hS hSfin r hP hQ hC T').ofNatIsoRight c₁
  let B₀ := tensorCoinvariantAdjunction hB T₀
  let B₁ := tensorCoinvariantAdjunction hB T₁
  let e₀ := (A₀.leftAdjointUniq B₀).hom.app X
  let e₁ := (A₁.leftAdjointUniq B₁).hom.app X
  let v := (compactCoinvariantPrecomp hC a).app ((Ind).obj X)
  let w := (compactCoinvariantPrecomp hB a₀).app X
  let τ (W : ModuleCat.{u} ℂ) := tensorRightFactorMap hB (trivialCoefficients Q W) a₀
  have hA (W : ModuleCat.{u} ℂ) (f : (G).obj ((Ind).obj X) ⟶ W) :
      A₁.homEquiv X W (v ≫ f) = A₀.homEquiv X W f ≫ τ W := by
    let L := trivialCoefficients P W
    let s := tensorRightFactorMap hC L a
    let y := (tensorRight T hC).obj L
    let y' := (tensorRight T' hC).obj L
    let h₀ : HasCommonCompactUnit D hD hDfin hP y :=
      hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T W
        (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T)
    let h₁ : HasCommonCompactUnit D hD hDfin hP y' :=
      hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T' W
        (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T')
    let E₀ := bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ y h₀ X
    let E₁ := bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ y' h₁ X
    let g := (tensorCoinvariantAdjunction hC T).homEquiv ((Ind).obj X) W f
    have hv : (tensorCoinvariantAdjunction hC T').homEquiv ((Ind).obj X) W (v ≫ f) =
        g ≫ s :=
      tensorCoinvariantAdjunction_homEquiv_factor hC T a ((Ind).obj X) W f
    have hpost : E₁ (g ≫ s) = E₀ g ≫ (Res).map s :=
      bernsteinHomEquivOfCommonUnit_postcomp D hD hDfin S hS hSfin r hP hQ y h₀ X h₁ g s
    have hc : (Res).map s ≫ c₁.hom.app W = c₀.hom.app W ≫ τ W :=
      restrictCompactTrivialTensorIso_factor r hB hC T a W
    simp only [A₀, A₁, Adjunction.homEquiv_ofNatIsoRight_apply,
      bernsteinTensorCoinvariantAdjunction, bernsteinCommonAdjunction,
      Adjunction.mkOfHomEquiv_homEquiv, Equiv.trans_apply]
    change E₁ ((tensorCoinvariantAdjunction hC T').homEquiv ((Ind).obj X) W (v ≫ f)) ≫ c₁.hom.app W =
      (E₀ g ≫ c₀.hom.app W) ≫ τ W
    rw [hv, hpost, Category.assoc, hc, Category.assoc]
  let W := (tensorRight (finiteDualModule hB T₀) hB ⋙ coinvariantFunctor Q).obj X
  have hB₁ : B₁.homEquiv X W w = B₀.homEquiv X W (𝟙 W) ≫ τ W := by
    exact (congrArg (B₁.homEquiv X W) (Category.comp_id w).symm).trans
      (tensorCoinvariantAdjunction_homEquiv_factor hB T₀ a₀ X W (𝟙 W))
  change v ≫ e₀ = e₁ ≫ w
  apply (A₁.homEquiv X W).injective
  have he₀ : A₀.homEquiv X W e₀ = B₀.homEquiv X W (𝟙 W) := by
    exact (congrArg (A₀.homEquiv X W) (Category.comp_id e₀).symm).trans
      (leftAdjointUniq_homEquiv_comp A₀ B₀ X W (𝟙 W))
  exact (hA W e₀).trans ((congrArg (· ≫ τ W) he₀).trans
    (hB₁.symm.trans (leftAdjointUniq_homEquiv_comp A₁ B₁ X W w).symm))

end ClassicalFPP.PairHecke
