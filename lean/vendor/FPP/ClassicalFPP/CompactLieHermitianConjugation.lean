import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.PairHermitianDualExact

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.PairConjugation

variable {B g k : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing k] [LieAlgebra ℂ k] {P : GKCoordinates B g} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]

/-- Conjugation restricts along a compatible Lie inclusion with unchanged compact group. -/
def restrictLie (γ : PairConjugation P) (i : k →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
    (ht : i.comp K.inclusion = P.inclusion)
    (ha : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
    (c : k ≃ₛₗ[starRingEnd ℂ] k) (hc : ∀ x, i (c x) = γ.lie (i x)) : PairConjugation K where
  coordinate := γ.coordinate
  lie := c
  involutive x := hi ((hc (c x)).trans ((congrArg γ.lie (hc x)).trans (γ.involutive (i x))))
  bracket x y := hi (by rw [hc, LieHom.map_lie, γ.bracket, LieHom.map_lie, hc, hc])
  adjoint p x := hi <| calc
    i (c (atPoint p.ofConv K.adjoint x)) = γ.lie (i (atPoint p.ofConv K.adjoint x)) := hc _
    _ = γ.lie (atPoint p.ofConv P.adjoint (i x)) :=
      congrArg γ.lie (atPoint_natural p.ofConv i.toLinearMap ha x).symm
    _ = atPoint (γ.coordinate.point p).ofConv P.adjoint (γ.lie (i x)) := γ.adjoint p (i x)
    _ = i (atPoint (γ.coordinate.point p).ofConv K.adjoint (c x)) :=
      (congrArg (atPoint (γ.coordinate.point p).ofConv P.adjoint) (hc x).symm).trans
        (atPoint_natural (γ.coordinate.point p).ofConv i.toLinearMap ha (c x))
  inclusion t := hi <| calc
    i (c (K.inclusion t)) = γ.lie (i (K.inclusion t)) := hc _
    _ = γ.lie (P.inclusion t) := congrArg γ.lie (DFunLike.congr_fun ht t)
    _ = P.inclusion (γ.coordinate.tangent t) := γ.inclusion t
    _ = i (K.inclusion (γ.coordinate.tangent t)) := (DFunLike.congr_fun ht _).symm

end ClassicalFPP.PairConjugation

namespace ClassicalFPP.Representations

universe u
variable {B g k : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing k] [LieAlgebra ℂ k] {P : GKCoordinates B g} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]
  (γ : PairConjugation P) (i : k →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
  (ht : i.comp K.inclusion = P.inclusion)
  (ha : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
  (c : k ≃ₛₗ[starRingEnd ℂ] k) (hc : ∀ x, i (c x) = γ.lie (i x))
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)

local notation "Res" => restrictLieFunctor i ht ha
local notation "γK" => PairConjugation.restrictLie γ i hi ht ha c hc
local notation "HP" => restrictedHermitianDualFunctor γ hB hP
local notation "HK" => restrictedHermitianDualFunctor (γK) hB hK

private def dualAlongEquality {V : Type u} [AddCommGroup V] [Module ℂ V]
    {a b : TauCeti.Comodule ℂ B V} (h : a = b) :
    RestrictedDual a hB ≃ₗ[ℂ] RestrictedDual b hB := by
  cases h
  exact LinearEquiv.refl ℂ _

private theorem dualAlongEquality_evaluation {V : Type u} [AddCommGroup V] [Module ℂ V]
    {a b : TauCeti.Comodule ℂ B V} (h : a = b) (f : RestrictedDual a hB) :
    restrictedDualEvaluation b hB (dualAlongEquality hB h f) =
      restrictedDualEvaluation a hB f := by
  cases h
  rfl

private theorem dualAlongEquality_colinear {V : Type u} [AddCommGroup V] [Module ℂ V]
    {a b : TauCeti.Comodule ℂ B V} (h : a = b) :
    let e := (dualAlongEquality hB h).toLinearMap
    (restrictedDualCoaction b hB).coact ∘ₗ e =
      e.rTensor B ∘ₗ (restrictedDualCoaction a hB).coact := by
  cases h
  change _ ∘ₗ LinearMap.id = (LinearMap.id : RestrictedDual a hB →ₗ[ℂ] _).rTensor B ∘ₗ _
  rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]

local notation "D" => fun X ↦ restrictedHermitianDual X γ hB hP
local notation "E" => fun X ↦ restrictedHermitianDual (Functor.obj (Res) X) (γK) hB hK
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP
local notation "evK" => fun X ↦ restrictedHermitianEvaluation (Functor.obj (Res) X) (γK) hB hK

private theorem conjugateRestriction_coaction (X : Representations.{u} P) :
    (conjugateModule X γ hB).coaction =
      (conjugateModule ((Res).obj X) (γK) hB).coaction := by
  rw [conjugateModule_coaction, conjugateModule_coaction,
    show ((Res).obj X).coaction = X.coaction from inflate_coaction i ht ha X]
  rfl

private def dualRestrictionLinear (X : Representations.{u} P) :
    (D X).V ≃ₗ[ℂ] (E X).V :=
  dualAlongEquality hB (conjugateRestriction_coaction γ i hi ht ha c hc hB X)

local notation "L" => dualRestrictionLinear γ i hi ht ha c hc hB hP hK

private theorem dualRestriction_eval (X : Representations.{u} P)
    (f : (D X).V) (v : X.V) : evK X (L X f) v = ev X f v :=
  LinearMap.congr_fun
    (dualAlongEquality_evaluation hB (conjugateRestriction_coaction γ i hi ht ha c hc hB X) f)
    (ConjugateSpace.of X.V v)

private def dualRestrictionIso (X : Representations.{u} P) :
    (Res).obj (D X) ≅ E X := by
  refine isoOfLinearEquiv (L X) ⟨?_, ?_⟩
  · intro x f
    apply restrictedHermitianEvaluation_injective ((Res).obj X) (γK) hB hK
    apply LinearMap.ext
    intro v
    refine (dualRestriction_eval γ i hi ht ha c hc hB hP hK X
      ((D X).action (i x) f) v).trans ?_
    refine (restrictedHermitianDual_action_apply X γ hB hP (i x) f v).trans ?_
    refine Eq.trans ?_ (restrictedHermitianDual_action_apply ((Res).obj X) (γK) hB hK x (L X f) v).symm
    change -ev X f (X.action (γ.lie (i x)) v) =
      -evK X (L X f) (X.action (i (c x)) v)
    rw [hc]
    exact congrArg Neg.neg
      (dualRestriction_eval γ i hi ht ha c hc hB hP hK X f (X.action (γ.lie (i x)) v)).symm
  · have hr := restrictLieFunctor_coact i ht ha (D X)
    have hr' := congrArg (fun a : TauCeti.Comodule ℂ B (D X).V ↦ a.coact)
      (restrictedHermitianDual_coaction X γ hB hP)
    have ht' := congrArg (fun a : TauCeti.Comodule ℂ B (E X).V ↦ a.coact)
      (restrictedHermitianDual_coaction ((Res).obj X) (γK) hB hK)
    rw [hr, show (D X).coact = _ from hr', show (E X).coact = _ from ht']
    exact dualAlongEquality_colinear hB (conjugateRestriction_coaction γ i hi ht ha c hc hB X)

/-- Restriction along a compatible Lie inclusion preserves the Hermitian dual
and its evaluation on the underlying vector space. -/
def restrictedHermitianDual_restrictLieNatIso :
    HP ⋙ Res ≅ (Res).op ⋙ HK := by
  refine NatIso.ofComponents
    (fun X ↦ dualRestrictionIso γ i hi ht ha c hc hB hP hK X.unop) ?_
  intro X Y f
  apply hom_ext
  apply LinearMap.ext
  intro φ
  apply restrictedHermitianEvaluation_injective ((Res).obj Y.unop) (γK) hB hK
  apply LinearMap.ext
  intro v
  refine (dualRestriction_eval γ i hi ht ha c hc hB hP hK Y.unop
    (linearMap ((HP).map f) φ) v).trans ?_
  refine (restrictedHermitianDualFunctor_evaluation γ hB hP f.unop φ v).trans ?_
  refine (dualRestriction_eval γ i hi ht ha c hc hB hP hK X.unop
    φ (linearMap f.unop v)).symm.trans ?_
  exact (restrictedHermitianDualFunctor_evaluation (γK) hB hK ((Res).map f.unop)
    (L X.unop φ) v).symm

theorem restrictedHermitianDual_restrictLieNatIso_evaluation
    (X : Representations.{u} P) (f : ((HP).obj (Opposite.op X)).V) (v : X.V) :
    restrictedHermitianEvaluation ((Res).obj X) (γK) hB hK
      (linearMap ((restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK).hom.app
        (Opposite.op X)) f) v =
    restrictedHermitianEvaluation X γ hB hP f v :=
  dualRestriction_eval γ i hi ht ha c hc hB hP hK X f v

end ClassicalFPP.Representations

namespace ClassicalFPP.CartanPair

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]

private theorem realConjugation_mem_k {x : ℂ ⊗[ℝ] g₀} (hx : x ∈ P.k) :
    complexificationConjugation g₀ x ∈ P.k := by
  obtain ⟨v, rfl⟩ := hx
  let j := complexificationLieHom P.kReal.incl
  change complexificationConjugation g₀ (j v) ∈ P.k
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    refine ⟨conj c ⊗ₜ[ℝ] y, ?_⟩
    exact (complexificationConjugation_tmul g₀ c (y : g₀)).symm
  | add x y h₁ h₂ => rw [map_add, map_add]; exact P.k.add_mem h₁ h₂

/-- Real conjugation on the complexified compact Lie algebra. -/
def compactLieConjugation : P.k ≃ₛₗ[starRingEnd ℂ] P.k where
  toFun x := ⟨complexificationConjugation g₀ (x : ℂ ⊗[ℝ] g₀), P.realConjugation_mem_k x.property⟩
  invFun x := ⟨complexificationConjugation g₀ (x : ℂ ⊗[ℝ] g₀), P.realConjugation_mem_k x.property⟩
  left_inv x := Subtype.ext (complexificationConjugation_involutive g₀ x)
  right_inv x := Subtype.ext (complexificationConjugation_involutive g₀ x)
  map_add' x y := Subtype.ext (map_add (complexificationConjugation g₀) (x : ℂ ⊗[ℝ] g₀) y)
  map_smul' c x := Subtype.ext (complexificationConjugation_smul g₀ c x)

end ClassicalFPP.CartanPair

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]

/-- The real structure on the algebraic compact Lie pair. -/
def compactLiePairConjugation (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hP : P.AdjointDefinedOverReal) : PairConjugation (P.compactLiePair hC) :=
  (P.pairCoordinatesConjugation hP).restrictLie P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) P.compactLieConjugation (fun _ ↦ rfl)

end ClassicalFPP.CartanPair

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- The same compact Lie conjugation with the compact Levi group. -/
def compactLieAtLeviGroupConjugation (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hP : P.AdjointDefinedOverReal) : PairConjugation (Q.compactLieAtLeviGroup hC) :=
  (Q.ambientPairConjugation hP).restrictLie P.k.incl Subtype.val_injective
    (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
    P.compactLieConjugation (fun _ ↦ rfl)

end ClassicalFPP.ProperThetaStableParabolic
