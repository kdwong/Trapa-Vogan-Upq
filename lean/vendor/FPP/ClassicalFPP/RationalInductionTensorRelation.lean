import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.RationalInductionTensor
import ClassicalFPP.EnvelopingTensorTranslation

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

set_option maxHeartbeats 1500000

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.restrictLieFunctor Representations.inflate

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hB : AlgebraicPointsSeparate B) (Z : Representations.{u} Q) (X : Representations.{u} P)

private abbrev restrictedX : Representations.{u} Q := (restrictLieFunctor H.incl hinc hi).obj X

local notation "Xᵣ" => restrictedX H P Q hi hinc X
local notation "Zₓ" => tensorProduct Z Xᵣ hB
local notation "I" => pairModule H P Q Z hP hi hinc hder
local notation "Iₓ" => pairModule H P Q Zₓ hP hi hinc hder
local notation "Y" => tensorProduct I X hB
local notation "J" => compactLieInducedGenerator H Z.action


attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "V" => Z.V ⊗[ℂ] X.V
local notation "W" => U ⊗[ℂ] V

private def coefficientRepresentation : U →ₐ[ℂ] Module.End ℂ V :=
  let j : Module.End ℂ X.V →ₐ[ℂ] (Module.End ℂ Z.V ⊗[ℂ] Module.End ℂ X.V) :=
    Algebra.TensorProduct.includeRight
  Module.endTensorEndAlgHom.comp (j.comp (UniversalEnvelopingAlgebra.lift ℂ X.action))

local notation "ρ" => coefficientRepresentation H P Q Z X

private theorem coefficientRepresentation_tmul (u : U) (z : Z.V) (v : X.V) :
    ρ u (z ⊗ₜ[ℂ] v) = z ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.lift ℂ X.action u v := by
  simp only [coefficientRepresentation, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply]

private abbrev factorAction (x : H) : V →ₗ[ℂ] V := (Z.action x).rTensor X.V
private abbrev rightMultiplier (x : H) : W →ₗ[ℂ] W :=
  ((LinearMap.mul ℂ U).flip (ι (x : g))).rTensor V

local notation "A" => factorAction H P Q Z X
local notation "R" => rightMultiplier H P Q Z X

private theorem coefficientRepresentation_commutes (x : H) (u : U) (w : V) :
    A x (ρ u w) = ρ u (A x w) := by
  have hc : (A x).comp (ρ u) = (ρ u).comp (A x) := by
    apply TensorProduct.ext'
    intro z v
    simp only [LinearMap.comp_apply, factorAction, LinearMap.rTensor_tmul,
      coefficientRepresentation_tmul]
  exact DFunLike.congr_fun hc w

private theorem diagonal_action (x : H) :
    (Zₓ).action x = A x + ρ (ι (x : g)) := by
  apply TensorProduct.ext'
  intro z v
  have h : ((Zₓ).action x) (z ⊗ₜ[ℂ] v) =
      Z.action x z ⊗ₜ[ℂ] v + z ⊗ₜ[ℂ] (Xᵣ).action x v :=
    tensorProduct_action_tmul Z Xᵣ hB x z v
  refine h.trans ?_
  let w : X.V := v
  change _ = Z.action x z ⊗ₜ[ℂ] w + ρ (ι (x : g)) (z ⊗ₜ[ℂ] w)
  rw [coefficientRepresentation_tmul, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private abbrev sourceRelation (x : H) : W →ₗ[ℂ] W :=
  let d : V →ₗ[ℂ] V := (Zₓ).action x
  R x - d.lTensor U

private abbrev tensorRelation (x : H) : W →ₗ[ℂ] W :=
  R x - (A x).lTensor U

local notation "L" => sourceRelation H P Q hi hinc hB Z X
local notation "R₀" => tensorRelation H P Q Z X
local notation "T" => envelopingTensorTranslationEquiv ρ

private theorem translation_sourceRelation (x : H) :
    (T).toLinearMap.comp (L x) = (R₀ x).comp (T).toLinearMap := by
  apply TensorProduct.ext'
  intro u w
  let d : V →ₗ[ℂ] V := (Zₓ).action x
  have hd : d = A x + ρ (ι (x : g)) := diagonal_action H P Q hi hinc hB Z X x
  change envelopingTensorTranslation ρ LinearMap.id
    ((u * ι (x : g)) ⊗ₜ[ℂ] w - u ⊗ₜ[ℂ] d w) =
    R₀ x (envelopingTensorTranslation ρ LinearMap.id (u ⊗ₜ[ℂ] w))
  rw [map_sub, envelopingTensorTranslation_mul_ι, hd]
  simp only [LinearMap.add_apply, TensorProduct.tmul_add, map_add,
    envelopingTensorTranslation_coefficient ρ LinearMap.id (A x) (coefficientRepresentation_commutes H P Q Z X x)]
  change R x (envelopingTensorTranslation ρ LinearMap.id (u ⊗ₜ[ℂ] w)) + _ - (_ + _) =
    R x (envelopingTensorTranslation ρ LinearMap.id (u ⊗ₜ[ℂ] w)) - _
  abel

private theorem translation_tensorRelation (x : H) :
    (T).symm.toLinearMap.comp (R₀ x) = (L x).comp (T).symm.toLinearMap := by
  apply LinearMap.ext
  intro w
  change (T).symm (R₀ x w) = L x ((T).symm w)
  apply (T).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun (translation_sourceRelation H P Q hi hinc hB Z X x) ((T).symm w)
  change T (L x ((T).symm w)) = R₀ x (T ((T).symm w)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private abbrev inducedQuotient {E : Type u} [AddCommGroup E] [Module ℂ E]
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ E) :
    U ⊗[ℂ] E →ₗ[ℂ] compactLieInducedModule H d :=
  (compactLieInductionRelations H d).mkQ.restrictScalars ℂ

private theorem inducedQuotient_balances {E : Type u} [AddCommGroup E] [Module ℂ E]
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ E) (u : U) (x : H) (e : E) :
    inducedQuotient H d ((u * ι (x : g)) ⊗ₜ[ℂ] e) =
      inducedQuotient H d (u ⊗ₜ[ℂ] d x e) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change (compactLieInductionRelations H d).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have he : ι (x : g) ⊗ₜ[ℂ] e - (1 : U) ⊗ₜ[ℂ] d x e ∈
      compactLieInductionRelations H d := Submodule.subset_span ⟨x, e, rfl⟩
  simpa only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    (compactLieInductionRelations H d).smul_mem u he

local notation "p" => inducedQuotient H (Representations.action (Zₓ))
local notation "qZ" => inducedQuotient H Z.action
local notation "Jₐ" => TensorProduct.assoc ℂ U Z.V X.V
local notation "q" => LinearMap.comp (LinearMap.rTensor X.V qZ) (LinearEquiv.toLinearMap (LinearEquiv.symm Jₐ))
local notation "t" => LinearEquiv.toLinearMap T
local notation "s" => LinearEquiv.toLinearMap (LinearEquiv.symm T)

private theorem q_apply (u : U) (z : Z.V) (v : X.V) :
    q (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)) = qZ (u ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] v := rfl

private theorem sourceRelation_comp_zero (x : H) : (p).comp (L x) = 0 := by
  apply TensorProduct.ext'
  intro u w
  let d : V →ₗ[ℂ] V := (Zₓ).action x
  let a : W →ₗ[ℂ] compactLieInducedModule H (Zₓ).action := p
  change a (((u * ι (x : g)) ⊗ₜ[ℂ] w : W) - u ⊗ₜ[ℂ] d w) = 0
  exact (map_sub a _ _).trans (sub_eq_zero.mpr (inducedQuotient_balances H (Zₓ).action u x w))

private theorem tensorRelation_comp_zero (x : H) : (q).comp (R₀ x) = 0 := by
  apply TensorProduct.ext'
  intro u w
  change q (R₀ x (u ⊗ₜ[ℂ] w)) = 0
  induction w using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, add_zero]
  | tmul z v =>
    change q ((u * ι (x : g)) ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v) -
      u ⊗ₜ[ℂ] (Z.action x z ⊗ₜ[ℂ] v)) = 0
    rw [map_sub, q_apply, q_apply, inducedQuotient_balances, sub_self]

private theorem forward_respectsRelations (u : U) (x : H) (w : V) :
    (q).comp t ((u * ι (x : g)) ⊗ₜ[ℂ] w) =
      (q).comp t (u ⊗ₜ[ℂ] (Zₓ).action x w) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change q (t (L x (u ⊗ₜ[ℂ] w))) = 0
  have ht := DFunLike.congr_fun (translation_sourceRelation H P Q hi hinc hB Z X x) (u ⊗ₜ[ℂ] w)
  change t (L x (u ⊗ₜ[ℂ] w)) = R₀ x (t (u ⊗ₜ[ℂ] w)) at ht
  rw [ht]
  exact DFunLike.congr_fun (tensorRelation_comp_zero H P Q Z X x) (t (u ⊗ₜ[ℂ] w))

private theorem inverse_respectsRelations (u : U) (x : H) (z : Z.V) (v : X.V) :
    (p).comp s ((u * ι (x : g)) ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)) =
      (p).comp s (u ⊗ₜ[ℂ] (Z.action x z ⊗ₜ[ℂ] v)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change p (s (R₀ x (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)))) = 0
  have hs := DFunLike.congr_fun (translation_tensorRelation H P Q hi hinc hB Z X x)
    (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v))
  change s (R₀ x (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v))) = L x (s (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v))) at hs
  rw [hs]
  exact DFunLike.congr_fun (sourceRelation_comp_zero H P Q hi hinc hB Z X x)
    (s (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)))

private def descendedForward : (Iₓ).V →ₗ[ℂ] (Y).V :=
  ((compactLieInductionRelations H (Zₓ).action).restrictScalars ℂ).liftQ ((q).comp t)
    (relations_le_ker_of_balanced H (Zₓ).action _ (forward_respectsRelations H P Q hi hinc hB Z X))

private def descendedInverse : (Y).V →ₗ[ℂ] (Iₓ).V := by
  let k := TensorProduct.curry (((p).comp s).comp (Jₐ).toLinearMap)
  refine TensorProduct.lift (((compactLieInductionRelations H Z.action).restrictScalars ℂ).liftQ k ?_)
  apply relations_le_ker_of_balanced
  intro u x z
  apply LinearMap.ext
  intro v
  exact inverse_respectsRelations H P Q hi hinc hB Z X u x z v

local notation "F" => descendedForward H P Q hP hi hinc hder hB Z X
local notation "G" => descendedInverse H P Q hP hi hinc hder hB Z X

private theorem descendedForward_comp (w : W) : F (p w) = q (t w) := rfl

private theorem descendedInverse_comp (w : W) : G (q w) = p (s w) := by
  let pre : W →ₗ[ℂ] (Iₓ).V := (G).comp q
  let post : W →ₗ[ℂ] (Iₓ).V := (p).comp s
  have h : pre = post := by
    apply TensorProduct.ext'
    intro u w
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul z v => rfl
  exact DFunLike.congr_fun h w

private theorem q_surjective : Function.Surjective (q) :=
  (LinearMap.rTensor_surjective X.V (compactLieInductionRelations H Z.action).mkQ_surjective).comp
    (Jₐ).symm.surjective

/-- The tensor identity for enveloping induction on the underlying vector spaces. -/
def pairInducedTensorLinearEquiv : (Iₓ).V ≃ₗ[ℂ] (Y).V := by
  refine LinearEquiv.ofLinearMap (F) (G) ?_ ?_
  · apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := q_surjective H P Q Z X y
    change F (G (q w)) = q w
    rw [descendedInverse_comp, descendedForward_comp]
    exact congrArg (q) ((T).apply_symm_apply w)
  · apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := (compactLieInductionRelations H (Zₓ).action).mkQ_surjective y
    let w' : W := w
    change G (F (p w')) = p w'
    let a : W →ₗ[ℂ] (Iₓ).V := p
    have h₁ : G (F (a w')) = G (q (t w')) :=
      congrArg (G) (descendedForward_comp H P Q hP hi hinc hder hB Z X w')
    have h₂ : G (q (t w')) = a (s (t w')) :=
      descendedInverse_comp H P Q hP hi hinc hder hB Z X (t w')
    exact h₁.trans (h₂.trans (congrArg a ((T).symm_apply_apply w')))

private abbrev leftMultiplier (x : g) : W →ₗ[ℂ] W :=
  ((LinearMap.mul ℂ U) (ι x)).rTensor V

local notation "Lₓ" => leftMultiplier H P Q Z X

private theorem inducedQuotient_leftMul {E : Type u} [AddCommGroup E] [Module ℂ E]
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ E) (x : g) (u : U) (e : E) :
    inducedQuotient H d ((ι x * u) ⊗ₜ[ℂ] e) =
      ι x • inducedQuotient H d (u ⊗ₜ[ℂ] e) :=
  (compactLieInductionRelations H d).mkQ.map_smul (ι x) (u ⊗ₜ[ℂ] e)

private theorem sourceQuotient_leftAction (x : g) :
    (p).comp (Lₓ x) = ((Iₓ).action x).comp p := by
  apply TensorProduct.ext'
  intro u w
  exact inducedQuotient_leftMul H (Zₓ).action x u w

private theorem tensorQuotient_leftAction (x : g) :
    (q).comp (Lₓ x + (ρ (ι x)).lTensor U) = ((Y).action x).comp q := by
  apply TensorProduct.ext'
  intro u w
  let l : V →ₗ[ℂ] (Y).V :=
    ((q).comp (Lₓ x + (ρ (ι x)).lTensor U)).comp (TensorProduct.mk ℂ U V u)
  let r : V →ₗ[ℂ] (Y).V := (((Y).action x).comp q).comp (TensorProduct.mk ℂ U V u)
  have hr : l = r := by
    apply TensorProduct.ext'
    intro z v
    change q (((ι x * u) ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)) +
      (u ⊗ₜ[ℂ] ρ (ι x) (z ⊗ₜ[ℂ] v))) = (Y).action x (q (u ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)))
    rw [coefficientRepresentation_tmul, UniversalEnvelopingAlgebra.lift_ι_apply, map_add, q_apply,
      q_apply, q_apply, inducedQuotient_leftMul]
    exact (tensorProduct_action_tmul I X hB x (qZ (u ⊗ₜ[ℂ] z)) v).symm
  exact DFunLike.congr_fun hr w

private theorem translation_leftMultiplier (x : g) :
    (t).comp (Lₓ x) = (Lₓ x + (ρ (ι x)).lTensor U).comp t := by
  apply TensorProduct.ext'
  intro u w
  exact envelopingTensorTranslation_ι_mul ρ u x w

private theorem descendedForward_intertwines (x : g) (y : (Iₓ).V) :
    F ((Iₓ).action x y) = (Y).action x (F y) := by
  obtain ⟨w, rfl⟩ := (compactLieInductionRelations H (Zₓ).action).mkQ_surjective y
  let a : W := w
  let b : W →ₗ[ℂ] (Y).V := q
  change F ((Iₓ).action x (p a)) = (Y).action x (F (p a))
  have hb (v : W) : F (p v) = b (t v) :=
    descendedForward_comp H P Q hP hi hinc hder hB Z X v
  calc
    _ = F (p (Lₓ x a)) :=
      congrArg (F) (DFunLike.congr_fun (sourceQuotient_leftAction H P Q hP hi hinc hder hB Z X x) a).symm
    _ = b (t (Lₓ x a)) := hb _
    _ = b ((Lₓ x + (ρ (ι x)).lTensor U) (t a)) :=
      congrArg b (DFunLike.congr_fun (translation_leftMultiplier H P Q Z X x) a)
    _ = (Y).action x (b (t a)) :=
      DFunLike.congr_fun (tensorQuotient_leftAction H P Q hP hi hinc hder hB Z X x) (t a)
    _ = (Y).action x (F (p a)) := congrArg ((Y).action x) (hb a).symm

private theorem translation_one (w : V) : t ((1 : U) ⊗ₜ[ℂ] w) = (1 : U) ⊗ₜ[ℂ] w := by
  change envelopingTensorTranslation ρ LinearMap.id ((1 : U) ⊗ₜ[ℂ] w) = _
  have h : envelopingCoproduct (1 : U) = (1 : U) ⊗ₜ[ℂ] (1 : U) := by
    rw [map_one, Algebra.TensorProduct.one_def]
  rw [envelopingTensorTranslation_tmul, h]
  change (1 : U) ⊗ₜ[ℂ] ρ 1 w = (1 : U) ⊗ₜ[ℂ] w
  rw [map_one, Module.End.one_apply]

private theorem descendedForward_generator (z : Z.V) (v : X.V) :
    F (compactLieInducedGenerator H (Zₓ).action (z ⊗ₜ[ℂ] v)) =
      (compactLieInducedGenerator H Z.action z) ⊗ₜ[ℂ] v := by
  let w : W := (1 : U) ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] v)
  let b : W →ₗ[ℂ] (Y).V := q
  change F (p w) = b w
  have h : F (p w) = b (t w) := descendedForward_comp H P Q hP hi hinc hder hB Z X w
  exact h.trans (congrArg b (translation_one H P Q Z X (z ⊗ₜ[ℂ] v)))

private theorem pairInducedTensorHom_linearMap :
    linearMap (pairInducedTensorHom H P Q hP hi hinc hder hB Z X) = F := by
  let m := pairInducedTensorHom H P Q hP hi hinc hder hB Z X
  letI := (Y).envelopingModule
  letI : IsScalarTower ℂ U (Y).V := by
    constructor
    intro c a y
    exact LinearMap.congr_fun ((UniversalEnvelopingAlgebra.lift ℂ (Y).action).toLinearMap.map_smul c a) y
  let extend (f : (Iₓ).V →ₗ[ℂ] (Y).V)
      (hf : ∀ x y, f ((Iₓ).action x y) = (Y).action x (f y)) :
      compactLieInducedModule H (Zₓ).action →ₗ[U] (Y).V := by
    let f' : compactLieInducedModule H (Zₓ).action →ₗ[ℂ] (Y).V := f
    refine { toFun := f', map_add' := map_add f', map_smul' := ?_ }
    apply TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul f'
    intro x y
    change f ((Iₓ).action x y) = UniversalEnvelopingAlgebra.lift ℂ (Y).action (ι x) (f y)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hf x y
  let f := extend (linearMap m) (morphism_intertwines m).1
  let g := extend F (descendedForward_intertwines H P Q hP hi hinc hder hB Z X)
  have hfg : f = g := by
    apply LinearMap.ext_on_range (compactLieInducedGenerator_span H (Zₓ).action)
    intro w
    let j := compactLieInducedGenerator H (Zₓ).action
    have hgen : (linearMap m).comp j = (F).comp j := by
      apply TensorProduct.ext'
      intro z v
      exact (pairInducedTensorHom_generator H P Q hP hi hinc hder hB Z X z v).trans
        (descendedForward_generator H P Q hP hi hinc hder hB Z X z v).symm
    exact DFunLike.congr_fun hgen w
  exact LinearMap.ext fun w ↦ DFunLike.congr_fun hfg w

/-- Enveloping induction commutes with tensoring by an ambient algebraic joint module. -/
def pairInducedTensorIso : Iₓ ≅ Y := by
  refine Representations.isoOfBijective (pairInducedTensorHom H P Q hP hi hinc hder hB Z X) ?_
  have h := (pairInducedTensorLinearEquiv H P Q hP hi hinc hder hB Z X).bijective
  change Function.Bijective (F) at h
  exact (pairInducedTensorHom_linearMap H P Q hP hi hinc hder hB Z X).symm ▸ h

end ClassicalFPP.RationalInduction
