import ClassicalFPP.CompactTopLieHomology
import ClassicalFPP.CompactOppositeNilradicalHomology
import ClassicalFPP.TensorActionInvariants

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "iN" => LieSubalgebra.incl (Q.compactOppositeNilradical)
private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) :=
  Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB

set_option backward.isDefEq.respectTransparency false in
private theorem nilradicalInclusion_colinear :
    ((iN).toLinearMap.rTensor B).comp (cN).coact = (O).adjoint.coact.comp (iN).toLinearMap := by
  letI := (O).adjoint
  exact (TauCeti.Subcomodule.subtype (Q.compactOppositeRadicalSubcomodule hC hB)).map_coact

local notation "bN" => LieHom.toLinearMap (LieAlgebra.ad ℂ (Q.compactOppositeNilradical))

private theorem nilradicalInclusion_atPoint (p : B →ₐ[ℂ] ℂ) (x : N) :
    atPoint p (O).adjoint ((iN) x) = (iN) (atPoint p (cN) x) :=
  atPoint_natural p (iN).toLinearMap (Q.nilradicalInclusion_colinear hC hB) x

private theorem nilradicalBracket_atPoint (p : B →ₐ[ℂ] ℂ) (x y : N) :
    atPoint p (cN) ((bN) x y) = (bN) (atPoint p (cN) x) (atPoint p (cN) y) := by
  apply Subtype.ext
  change (iN) (atPoint p (cN) ⁅x, y⁆) = ⁅(iN) (atPoint p (cN) x), (iN) (atPoint p (cN) y)⁆
  rw [← Q.nilradicalInclusion_atPoint hC hB p ⁅x, y⁆, (iN).map_lie x y]
  have he := (atPointLieEquiv p (O).adjoint
    (Q.compactOppositeParabolicPair_preservesBracket hC hB)).map_lie ((iN) x) ((iN) y)
  simpa only [atPointLieEquiv_apply, Q.nilradicalInclusion_atPoint hC hB] using he

variable (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))
local notation "ρN" => Y.action.toLinearMap.comp (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))

private theorem nilradicalCoefficient_atPoint (p : B →ₐ[ℂ] ℂ) (x : N) (v : Y.V) :
    atPoint p Y.coaction ((ρN) x v) = (ρN) (atPoint p (cN) x) (atPoint p Y.coaction v) := by
  change atPoint p Y.coaction (Y.action ((iN) x) v) =
    Y.action ((iN) (atPoint p (cN) x)) (atPoint p Y.coaction v)
  rw [← Q.nilradicalInclusion_atPoint hC hB p x]
  exact Y.atPoint_action p ((iN) x) v

private theorem nilradicalCoefficient_lie (x y : N) (v : Y.V) :
    (ρN) x ((ρN) y v) = (ρN) ((bN) x y) v + (ρN) y ((ρN) x v) := by
  change Y.action ((iN) x) (Y.action ((iN) y) v) =
    Y.action ⁅(iN) x, (iN) y⁆ v + Y.action ((iN) y) (Y.action ((iN) x) v)
  have h := DFunLike.congr_fun (Y.action.map_lie ((iN) x) ((iN) y)) v
  exact sub_eq_iff_eq_add.mp (by
    simpa only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply] using h.symm)

/-- The actual nilradical-invariant coefficient subspace. -/
abbrev compactOppositeNilradicalInvariants : Submodule ℂ Y.V := actionInvariantSubmodule (ρN)

/-- The rational compact Levi action on the actual nilradical invariants. -/
abbrev compactOppositeNilradicalInvariantCoaction :
    TauCeti.Comodule ℂ B (Q.compactOppositeNilradicalInvariants hC hB Y) :=
  actionInvariantComodule (cN) Y.coaction (ρN) hB (Q.nilradicalCoefficient_atPoint hC hB Y)

/-- Inclusion of the actual nilradical invariants respects the rational compact action. -/
theorem compactOppositeNilradicalInvariants_colinear :
    (Q.compactOppositeNilradicalInvariants hC hB Y).subtype.rTensor B ∘ₗ
        (Q.compactOppositeNilradicalInvariantCoaction hC hB Y).coact =
      Y.coaction.coact ∘ₗ (Q.compactOppositeNilradicalInvariants hC hB Y).subtype :=
  actionInvariantSubmodule_colinear (cN) Y.coaction (ρN) hB
    (Q.nilradicalCoefficient_atPoint hC hB Y)

section TensorInvariants

variable (Z : Representations.{u} Q.leviPair)
local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "ZY" => Representations.tensorProduct (VZ) Y hB
local notation "IY" => Q.compactOppositeNilradicalInvariants hC hB Y
local notation "cIY" => Q.compactOppositeNilradicalInvariantCoaction hC hB Y

set_option backward.isDefEq.respectTransparency false in
/-- Nilradical invariants of the actual normalized tensor coefficient factor
canonically through the Levi coefficient, on which the nilradical acts trivially. -/
def compactOppositeTensorNilradicalInvariantsEquiv :
    (VZ).V ⊗[ℂ] (IY) ≃ₗ[ℂ] Q.compactOppositeNilradicalInvariants hC hB (ZY) := by
  have ha : (ZY).action.toLinearMap.comp (iN).toLinearMap = tensorRightAction (ρN) (VZ).V := by
    apply LinearMap.ext
    intro x
    apply TensorProduct.ext'
    intro v w
    exact Q.compactOppositeLeviCoefficient_tensor_action_nilradical hC hB Z Y x v w
  exact (tensorActionInvariantsEquiv (ρN) (VZ).V).trans
    (LinearEquiv.ofEq _ _ (congrArg actionInvariantSubmodule ha).symm)

/-- The diagonal rational compact action on the factored invariant coefficient. -/
abbrev compactOppositeTensorInvariantCoaction : TauCeti.Comodule ℂ B ((VZ).V ⊗[ℂ] (IY)) :=
  letI := (VZ).coaction
  letI := cIY
  tensor ℂ B (VZ).V (IY)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical factorization of actual nilradical invariants is colinear. -/
def compactOppositeTensorNilradicalInvariantsHom :
    letI := Q.compactOppositeTensorInvariantCoaction hC hB Y Z
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (ZY)
    Hom ℂ B ((VZ).V ⊗[ℂ] (IY)) (Q.compactOppositeNilradicalInvariants hC hB (ZY)) := by
  letI := (VZ).coaction
  letI := Y.coaction
  letI := cIY
  letI := Q.compactOppositeTensorInvariantCoaction hC hB Y Z
  letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (ZY)
  letI : TauCeti.Comodule ℂ B ((VZ).V ⊗[ℂ] Y.V) := tensor ℂ B (VZ).V Y.V
  let i : Hom ℂ B (IY) Y.V := ⟨(IY).subtype, Q.compactOppositeNilradicalInvariants_colinear hC hB Y⟩
  let f := Hom.tensorMap (Hom.id ℂ B (VZ).V) i
  let e := Q.compactOppositeTensorNilradicalInvariantsEquiv hC hB Y Z
  refine ⟨e.toLinearMap, colinear_of_algebraicPoints hB
    (c := Q.compactOppositeTensorInvariantCoaction hC hB Y Z)
    (d := Q.compactOppositeNilradicalInvariantCoaction hC hB (ZY)) e.toLinearMap ?_⟩
  intro p z
  apply Subtype.ext
  have hi := atPoint_natural p (Q.compactOppositeNilradicalInvariants hC hB (ZY)).subtype
    (Q.compactOppositeNilradicalInvariants_colinear hC hB (ZY)) (e z)
  have ht := congrArg (fun a : TauCeti.Comodule ℂ B (ZY).V ↦ atPoint p a (e z).val)
    (Representations.tensorProduct_coaction (VZ) Y hB)
  exact (atPoint_natural p f.toLinearMap f.map_coact z).symm.trans (ht.symm.trans hi)

/-- Compact coinvariants of the determinant line and the factored invariant coefficient. -/
abbrev compactOppositeFactoredTopInvariantCoinvariants : Type u :=
  letI := rationalChainComodule (cN) (Q.compactOppositeTensorInvariantCoaction hC hB Y Z) Q.degree
  CompactHecke.RationalCoinvariants (C := B) (V := Chains (N) ((VZ).V ⊗[ℂ] (IY)) Q.degree)

end TensorInvariants

/-- Rational compact coinvariants of the actual determinant line tensored
with the nilradical-invariant coefficient space. -/
abbrev compactOppositeTopInvariantCoinvariants : Type u :=
  letI := rationalChainComodule (cN) (Q.compactOppositeNilradicalInvariantCoaction hC hB Y) Q.degree
  CompactHecke.RationalCoinvariants (C := B)
    (V := Chains (N) (Q.compactOppositeNilradicalInvariants hC hB Y) Q.degree)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual determinant coefficient factorization descends to compact coinvariants. -/
def compactOppositeTopInvariantTensorEquiv (Z : Representations.{u} Q.leviPair) :
    Q.compactOppositeFactoredTopInvariantCoinvariants hC hB Y Z ≃ₗ[ℂ]
      Q.compactOppositeTopInvariantCoinvariants hC hB
        (Representations.tensorProduct (Q.compactOppositeLeviCoefficient hC hB Z) Y hB) := by
  let V := Representations.tensorProduct (Q.compactOppositeLeviCoefficient hC hB Z) Y hB
  let d₁ := Q.compactOppositeTensorInvariantCoaction hC hB Y Z
  let d₂ := Q.compactOppositeNilradicalInvariantCoaction hC hB V
  letI := d₁
  letI := d₂
  letI := rationalChainComodule (cN) d₁ Q.degree
  letI := rationalChainComodule (cN) d₂ Q.degree
  let e := (Q.compactOppositeTensorNilradicalInvariantsEquiv hC hB Y Z).lTensor (⋀[ℂ]^Q.degree (N))
  let f := exteriorCoefficientHom (cN) d₁ d₂
    (Q.compactOppositeTensorNilradicalInvariantsHom hC hB Y Z) Q.degree
  have hf : f.toLinearMap = e.toLinearMap := rfl
  have he : LinearMap.ker e.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot_of_injective (f := e.toLinearMap) e.injective
  have hk : LinearMap.ker f.toLinearMap = ⊥ := (congrArg LinearMap.ker hf).trans he
  exact CompactHecke.coinvariantEquivOfSurjective f (by rw [hf]; exact e.surjective)
    (hk.le.trans bot_le)

variable [DecidableEq κ] (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual compact opposite nilradical top homology, including degree zero,
is the determinant tensor with nilradical invariants on compact coinvariants. -/
def compactOppositeTopHomologyIso :
    ModuleCat.of ℂ (Q.compactOppositeTopInvariantCoinvariants hC hB Y) ≅
      (Q.compactOppositeNilradicalChainComplex hC hB Y).homology Q.degree :=
  compactTopHomologyIso (cN) Y.coaction (ρN) (bN) hB
    (Q.nilradicalBracket_atPoint hC hB) (Q.nilradicalCoefficient_atPoint hC hB Y)
    (fun x y ↦ (lie_skew y x).symm) (Q.nilradicalCoefficient_lie hC hB Y) leibniz_lie
    S hS j₀ hj₀ (Q.compactOppositeNilradical_trace_ad_eq_zero hC hB)
    (Q.finrank_compactOppositeNilradical hC hB)

variable (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀)) [DecidableEq ι]
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "eM" => PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "eO" => PairHecke.enoughProjectives S hS hSfin (Q.compactOppositeParabolicPair_preservesBracket hC hB)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual bottom-layer multiplicity in the induction degree is computed by
the actual determinant line and nilradical-invariant normalized tensor coefficient. -/
def compactBottomLayer_compactHomIsoTopInvariants (Z : Representations.{u} Q.leviPair) :
    letI := eM; letI := eO
    ModuleCat.of ℂ (T ⟶ ((DB) Q.degree).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≅
      ModuleCat.of ℂ (Q.compactOppositeTopInvariantCoinvariants hC hB
        (Q.compactOppositeMultiplicityCoefficient hC hB T Z)) := by
  letI := eM
  letI := eO
  let V := Q.compactOppositeMultiplicityCoefficient hC hB T Z
  exact Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
      D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z Q.degree ≪≫
    (Q.compactOppositeTopHomologyIso hC hB V S hS j₀ hj₀).symm

local instance compactTopRestrictedTypeFinite :
    FiniteDimensional ℂ (Representations.restrictCompact (Q.compactLiePairRestriction hC) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "ResO" => Representations.restrictLieFunctor
  (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
  (Q.compactOppositeParabolicPair_inclusion hC hB)
  (Q.compactOppositeParabolicPair_adjoint hC hB)
local notation "TD" => Functor.obj (ResO)
    (Representations.finiteDualModule hB (Representations.restrictCompact (Q.compactLiePairRestriction hC) T))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact bottom-layer multiplicity is the compact coinvariant
space of the determinant, the normalized Levi coefficient and the nilradical
invariants of the restricted contragredient. -/
def compactBottomLayer_compactHomIsoFactoredInvariants (Z : Representations.{u} Q.leviPair) :
    letI := eM; letI := eO
    ModuleCat.of ℂ (T ⟶ ((DB) Q.degree).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≅
      ModuleCat.of ℂ (Q.compactOppositeFactoredTopInvariantCoinvariants hC hB (TD) Z) := by
  letI := eM
  letI := eO
  exact Q.compactBottomLayer_compactHomIsoTopInvariants hC hB S hS j₀ hj₀
      D hD hDfin hSfin i₀ h₀ T l hl h₁ Z ≪≫
    (Q.compactOppositeTopInvariantTensorEquiv hC hB (TD) Z).symm.toModuleIso

end ClassicalFPP.ProperThetaStableParabolic
