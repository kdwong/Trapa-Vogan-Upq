import ClassicalFPP.PairTrivialCoefficients
import ClassicalFPP.CompactCoinvariants
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- Relations for simultaneous Lie algebra and rational compact coinvariants. -/
def coinvariantRelations (X : Representations.{u} P) : Submodule ℂ X.V :=
  letI := X.coaction
  CompactHecke.coinvariantRelations A X.V ⊔ ⨆ x : g, LinearMap.range (X.action x)

/-- The simultaneous coinvariant space of an algebraic joint module. -/
abbrev coinvariantSpace (X : Representations.{u} P) : ModuleCat.{u} ℂ :=
  ModuleCat.of ℂ (X.V ⧸ coinvariantRelations X)

private theorem coinvariantRelations_le_ker_iff (X : Representations.{u} P)
    (W : ModuleCat.{u} ℂ) (F : X.V →ₗ[ℂ] W) :
    coinvariantRelations X ≤ LinearMap.ker F ↔ X.Intertwines (trivialCoefficients P W) F := by
  letI := X.coaction
  change CompactHecke.coinvariantRelations A X.V ⊔ (⨆ x : g, LinearMap.range (X.action x)) ≤
    LinearMap.ker F ↔ _
  rw [sup_le_iff, iSup_le_iff]
  constructor
  · rintro ⟨hK, hg⟩
    refine ⟨?_, ?_⟩
    · intro x v
      change F (X.action x v) = 0
      exact LinearMap.mem_ker.mp (hg x ⟨v, rfl⟩)
    · apply LinearMap.ext
      intro v
      unfold coact trivialCoefficients
      rw [coaction_ofCoefficients]
      exact ((CompactHecke.coinvariantRelations_le_ker_iff_coact F).mp hK v).symm
  · intro h
    refine ⟨(CompactHecke.coinvariantRelations_le_ker_iff_coact F).mpr ?_, ?_⟩
    · intro v
      have e := h.2
      unfold coact trivialCoefficients at e
      rw [coaction_ofCoefficients] at e
      exact (LinearMap.congr_fun e v).symm
    · intro x y hy
      obtain ⟨v, rfl⟩ := hy
      exact LinearMap.mem_ker.mpr (h.1 x v)

/-- The quotient to simultaneous coinvariants is equivariant for the trivial action on the target. -/
def coinvariantProjection (X : Representations.{u} P) :
    X ⟶ trivialCoefficients P (coinvariantSpace X) :=
  ofMap (coinvariantRelations X).mkQ ((coinvariantRelations_le_ker_iff X _ _).mp
    (Submodule.ker_mkQ (coinvariantRelations X)).ge)

private theorem coinvariantSpace_hom_ext (X : Representations.{u} P) {W : ModuleCat.{u} ℂ}
    {f g : coinvariantSpace X ⟶ W}
    (h : ∀ x, f.hom ((coinvariantRelations X).mkQ x) = g.hom ((coinvariantRelations X).mkQ x)) :
    f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (coinvariantRelations X).mkQ_surjective y
  exact h x

/-- Equivariant maps into a trivial module factor uniquely through simultaneous coinvariants. -/
def coinvariantHomLinearEquiv (X : Representations.{u} P) (W : ModuleCat.{u} ℂ) :
    (X ⟶ trivialCoefficients P W) ≃ₗ[ℂ] (coinvariantSpace X ⟶ W) where
  toFun f := ModuleCat.ofHom ((coinvariantRelations X).liftQ (linearMap f)
    ((coinvariantRelations_le_ker_iff X W _).mpr (morphism_intertwines f)))
  invFun f := coinvariantProjection X ≫ (trivialCoefficientsFunctor P).map f
  left_inv _ := hom_ext rfl
  right_inv _ := coinvariantSpace_hom_ext X fun _ ↦ rfl
  map_add' _ _ := coinvariantSpace_hom_ext X fun _ ↦ rfl
  map_smul' _ _ := coinvariantSpace_hom_ext X fun _ ↦ rfl

@[simp] theorem coinvariantHomLinearEquiv_mkQ (X : Representations.{u} P) (W : ModuleCat.{u} ℂ)
    (f : X ⟶ trivialCoefficients P W) (x : X.V) :
    (coinvariantHomLinearEquiv X W f).hom ((coinvariantRelations X).mkQ x) = linearMap f x := rfl

/-- The functor of simultaneous Lie algebra and compact coinvariants. -/
def coinvariantFunctor (P : GKCoordinates A g) [P.Presentation] : Representations.{u} P ⥤ ModuleCat.{u} ℂ where
  obj := coinvariantSpace
  map {X Y} f := coinvariantHomLinearEquiv X (coinvariantSpace Y) (f ≫ coinvariantProjection Y)
  map_id X := coinvariantSpace_hom_ext X fun _ ↦ rfl
  map_comp {X Y Z} f g := coinvariantSpace_hom_ext X fun _ ↦ rfl

instance (P : GKCoordinates A g) [P.Presentation] : (coinvariantFunctor.{u} P).Additive where
  map_add := by
    intro X Y f g
    exact coinvariantSpace_hom_ext X fun _ ↦ rfl

@[simp] theorem coinvariantFunctor_map_mkQ {X Y : Representations.{u} P} (f : X ⟶ Y) (x : X.V) :
    ((coinvariantFunctor P).map f).hom ((coinvariantRelations X).mkQ x) =
      (coinvariantRelations Y).mkQ (linearMap f x) := rfl

/-- Simultaneous coinvariants are left adjoint to the trivial coefficient functor. -/
def coinvariantAdjunction (P : GKCoordinates A g) [P.Presentation] :
    coinvariantFunctor.{u} P ⊣ trivialCoefficientsFunctor P :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X W ↦ (coinvariantHomLinearEquiv X W).toEquiv.symm
      homEquiv_naturality_left_symm := by
        intro X Y W f g
        exact coinvariantSpace_hom_ext X fun _ ↦ rfl
      homEquiv_naturality_right := by
        intro X W W' f g
        exact hom_ext rfl }

/-- At the full compact Lie algebra, the Lie relations already follow from the compact ones. -/
theorem coinvariantRelations_eq_compact
    (hfull : Function.Surjective P.inclusion) (X : Representations.{u} P) :
    letI := X.coaction
    coinvariantRelations X = CompactHecke.coinvariantRelations A X.V := by
  letI := X.coaction
  apply sup_eq_left.mpr
  apply iSup_le
  intro x
  obtain ⟨D, rfl⟩ := hfull x
  intro y hy
  obtain ⟨v, rfl⟩ := hy
  let f : WithConv (A →ₗ[ℂ] ℂ) := toConv (tangentFunctional A D)
  have hz : f (1 : A) = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  apply le_iSup (fun a : WithConv (A →ₗ[ℂ] ℂ) ↦
    LinearMap.range (CompactHecke.comoduleAction X.V a - a (1 : A) • LinearMap.id)) f
  refine ⟨v, ?_⟩
  change CompactHecke.comoduleAction X.V f v - f (1 : A) • v = (X.action (P.inclusion D)) v
  rw [hz, zero_smul, sub_zero, X.differential] <;> rfl

end ClassicalFPP.Representations
