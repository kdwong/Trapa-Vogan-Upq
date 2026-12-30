import ClassicalFPP.PairRestrictedDual
import ClassicalFPP.PairCategory

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation] (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => fun X ↦ restrictedDualModule X hB hP
local notation "evalDual" => fun X ↦ restrictedDualEvaluation (Representations.coaction X) hB

theorem restrictedDualModule_coaction (X : Representations.{u} P) :
    (restrictedDualModule X hB hP).coaction = restrictedDualCoaction X.coaction hB :=
  R.action_injective (action_coaction (restrictedDualModule X hB hP))

/-- The transpose of a pair homomorphism is a pair homomorphism of restricted duals. -/
def restrictedDualPairMap {X Y : Representations.{u} P} (f : X ⟶ Y) : D Y ⟶ D X := by
  letI := X.coaction
  letI := Y.coaction
  letI := (D X).coaction
  letI := (D Y).coaction
  let F := toComoduleHom (morphism_intertwines f)
  let G := restrictedDualTranspose X.coaction hB Y.coaction F
  have he (t : (D Y).V) (v : X.V) :
      evalDual X (G t) v = evalDual Y t (linearMap f v) :=
    restrictedDualTranspose_evaluation X.coaction hB Y.coaction F t v
  refine ofMap G.toLinearMap ⟨?_, by
    unfold Representations.coact
    rw [restrictedDualModule_coaction, restrictedDualModule_coaction]
    exact G.map_coact.symm⟩
  intro x t
  apply restrictedDualEvaluation_injective X.coaction hB
  apply LinearMap.ext
  intro v
  change evalDual X (G ((D Y).action x t)) v =
    evalDual X ((D X).action x (G t)) v
  calc
    evalDual X (G ((D Y).action x t)) v = evalDual Y ((D Y).action x t) (linearMap f v) :=
      he _ _
    _ = -evalDual Y t (Y.action x (linearMap f v)) :=
      restrictedDualModule_action_apply Y hB hP x t (linearMap f v)
    _ = -evalDual Y t (linearMap f (X.action x v)) :=
      congrArg (fun w ↦ -evalDual Y t w) ((morphism_intertwines f).1 x v).symm
    _ = -evalDual X (G t) (X.action x v) :=
      congrArg Neg.neg (he t (X.action x v)).symm
    _ = evalDual X ((D X).action x (G t)) v :=
      (restrictedDualModule_action_apply X hB hP x (G t) v).symm

@[simp] theorem restrictedDualPairMap_evaluation {X Y : Representations.{u} P} (f : X ⟶ Y)
    (t : (D Y).V) (v : X.V) :
    evalDual X (linearMap (restrictedDualPairMap hB hP f) t) v = evalDual Y t (linearMap f v) := by
  let := X.coaction
  let := Y.coaction
  let := (D X).coaction
  let := (D Y).coaction
  let F := toComoduleHom (morphism_intertwines f)
  change evalDual X (restrictedDualTranspose X.coaction hB Y.coaction F t) v =
    evalDual Y t (F v)
  exact restrictedDualTranspose_evaluation X.coaction hB Y.coaction F t v

/-- Restricted contragredience is a contravariant functor on algebraic joint modules. -/
def restrictedDualFunctor : (Representations.{u} P)ᵒᵖ ⥤ Representations.{u} P where
  obj X := D X.unop
  map f := restrictedDualPairMap hB hP f.unop
  map_id X := by
    apply hom_ext
    apply LinearMap.ext
    intro t
    apply restrictedDualEvaluation_injective X.unop.coaction hB
    apply LinearMap.ext
    intro v
    change evalDual X.unop (linearMap (restrictedDualPairMap hB hP (𝟙 X.unop)) t) v =
      evalDual X.unop t v
    rw [restrictedDualPairMap_evaluation, linearMap_id, LinearMap.id_apply]
  map_comp f g := by
    apply hom_ext
    apply LinearMap.ext
    intro t
    apply restrictedDualEvaluation_injective _ hB
    apply LinearMap.ext
    intro v
    change evalDual _ (linearMap (restrictedDualPairMap hB hP (g.unop ≫ f.unop)) t) v =
      evalDual _ (linearMap (restrictedDualPairMap hB hP g.unop)
        (linearMap (restrictedDualPairMap hB hP f.unop) t)) v
    rw [restrictedDualPairMap_evaluation, restrictedDualPairMap_evaluation, restrictedDualPairMap_evaluation,
      linearMap_comp, LinearMap.comp_apply]

end ClassicalFPP.Representations
