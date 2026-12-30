import ClassicalFPP.CompactRelativeProjectedComplex
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.PairTensor
import ClassicalFPP.PairSubquotients
import ClassicalFPP.CompactRelativeCoefficientChainMap

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Y : Representations P)

local notation "Aq" => g ⧸ H.toSubmodule
local notation "q" => H.toSubmodule.mkQ
local notation "Cq" => quotientAdjointComodule H P Q hi hB
private abbrev pairAdjointBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap

local notation "b" => pairAdjointBracket (g := g)

omit [FiniteDimensional ℂ g] in
private theorem pairBracket_closed (x y : H.toSubmodule) : b (x : g) (y : g) ∈ H.toSubmodule :=
  H.lie_mem x.property y.property

include hP in
private theorem pairBracket_atPoint (p : B →ₐ[ℂ] ℂ) (x y : g) :
    atPoint p P.adjoint (b x y) = b (atPoint p P.adjoint x) (atPoint p P.adjoint y) := by
  change atPoint p P.adjoint ⁅x, y⁆ = ⁅atPoint p P.adjoint x, atPoint p P.adjoint y⁆
  simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p P.adjoint hP).map_lie x y

omit [FiniteDimensional ℂ g] in
include hi hB in
private theorem quotientAdjoint_colinear :
    ((q).rTensor B).comp P.adjoint.coact = (Cq).coact.comp q :=
  colinear_of_algebraicPoints hB (c := P.adjoint) (d := Cq) q
    (fun p x ↦ (atPoint_quotientAdjoint H P Q hi hB p x).symm)

local notation "δA" => rationalChainComodule (Cq) Y.coaction

include hP hi hB hinc hder in
private theorem quotientDiagonal_from_tangent (n : ℕ) (D : AlgebraicGroupLieAlgebra ℂ B) :
    letI := δA n
    quotientDiagonalAction H.toSubmodule n Y.action.toLinearMap b (pairBracket_closed H) (Q.inclusion D) =
      CompactHecke.comoduleAction (Chains Aq Y.V n) (toConv (tangentFunctional B D)) := by
  let E := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  let _ : TauCeti.Comodule ℂ B (⋀[ℂ]^n Aq) := exteriorPowerComodule (Cq) n
  let _ : TauCeti.Comodule ℂ B Y.V := Y.coaction
  let _ : TauCeti.Comodule ℂ B (Chains Aq Y.V n) := δA n
  apply TensorProduct.ext'
  intro w v
  have he := LinearMap.congr_fun (E.differential D) w
  have hv := LinearMap.congr_fun (Y.differential D) v
  have hd := RationalComodule.differential_tensor D w v
  change coactComponent (tangentFunctional B D) (w ⊗ₜ[ℂ] v) =
      coactComponent (tangentFunctional B D) w ⊗ₜ[ℂ] v +
        w ⊗ₜ[ℂ] coactComponent (tangentFunctional B D) v at hd
  simp only [quotientDiagonalAction, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    CompactHecke.comoduleAction_apply, hd]
  have hec : E.coaction = exteriorPowerComodule (Cq) n :=
    (inferInstance : Q.Presentation).action_injective (Representations.action_coaction E)
  rw [hec] at he
  change E.action (Q.inclusion D) w = coactComponent (tangentFunctional B D) w at he
  change Y.action (P.inclusion D) v = coactComponent (tangentFunctional B D) v at hv
  rw [← he, ← hv, ← show (Q.inclusion D : g) = P.inclusion D from DFunLike.congr_fun hinc D]
  rfl

include hP hi hB hinc hder in
private theorem quotientDiagonalFunctionals (hQ : Function.Surjective Q.inclusion) (n : ℕ) :
    letI := δA n
    ∀ x : H.toSubmodule, ∃ l : B →ₗ[ℂ] ℂ, l (1 : B) = 0 ∧
      quotientDiagonalAction H.toSubmodule n Y.action.toLinearMap b (pairBracket_closed H) x =
        CompactHecke.comoduleAction (Chains Aq Y.V n) (toConv l) := by
  intro x
  obtain ⟨D, rfl⟩ := hQ (show H from x)
  refine ⟨tangentFunctional B D, ?_, quotientDiagonal_from_tangent H P Q hP hi hB hinc hder Y n D⟩
  change Coalgebra.counit (D.val (1 : B)) = 0
  rw [D.val.map_one_eq_zero, map_zero]

include hP hi hB hinc hder in
/-- Relative chains of an algebraic pair, after taking rational coinvariants, are the
rational coinvariants on the exterior powers of the quotient with coefficients. -/
def compactPairExteriorEquiv (hQ : Function.Surjective Q.inclusion) (n : ℕ) :
    letI := δA n
    CompactRelativeChains P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule hB
      (pairBracket_atPoint P hP) Y.atPoint_action (atPoint_subpair_stable H P Q hi) n ≃ₗ[ℂ]
      CompactHecke.RationalCoinvariants (C := B) (V := Chains Aq Y.V n) :=
  compactRelativeExteriorEquiv P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule
    (pairBracket_closed H) hB (pairBracket_atPoint P hP) Y.atPoint_action (atPoint_subpair_stable H P Q hi)
    Cq (quotientAdjoint_colinear H P Q hi hB) n
    (quotientDiagonalFunctionals H P Q hP hi hB hinc hder Y hQ n)

private theorem pairChainAction_compatible (x y : g) (v : Y.V) :
    Y.action x (Y.action y v) = Y.action (b x y) v + Y.action y (Y.action x v) := by
  have h : Y.action ⁅x, y⁆ v = Y.action x (Y.action y v) - Y.action y (Y.action x v) := by
    simpa only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply] using
      DFunLike.congr_fun (Y.action.map_lie x y) v
  exact sub_eq_iff_eq_add.mp h.symm

/-- The relative Lie algebra chain complex of a pair coefficient on compact coinvariants. -/
def compactPairRelativeChainComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  compactRelativeChainComplex P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule hB
    (pairBracket_atPoint P hP) Y.atPoint_action (atPoint_subpair_stable H P Q hi)
    (fun x y ↦ (lie_skew y x).symm) (pairChainAction_compatible P Y) (fun x y z ↦ leibniz_lie x y z)


/-- The projection of absolute chains to relative compact coinvariants. -/
abbrev compactPairRelativeChainProjection (n : ℕ) :=
  compactRelativeAbsoluteProjection P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule hB
    (pairBracket_atPoint P hP) Y.atPoint_action (atPoint_subpair_stable H P Q hi) n

include hP hi hB hinc hder in
/-- The exterior comparison sends an absolute representative to its projected exterior tensor. -/
theorem compactPairExteriorEquiv_projection (hQ : Function.Surjective Q.inclusion) (n : ℕ)
    (v : Chains g Y.V n) :
    letI := δA n
    compactPairExteriorEquiv H P Q hP hi hB hinc hder Y hQ n
        (compactPairRelativeChainProjection H P Q hP hi hB Y n v) =
      (CompactHecke.coinvariantRelations B (Chains Aq Y.V n)).mkQ
        (quotientChainMap H.toSubmodule n v) :=
  compactRelativeExteriorEquiv_apply P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule
    (pairBracket_closed H) hB (pairBracket_atPoint P hP) Y.atPoint_action
    (atPoint_subpair_stable H P Q hi) Cq (quotientAdjoint_colinear H P Q hi hB) n
    (quotientDiagonalFunctionals H P Q hP hi hB hinc hder Y hQ n) v

/-- Every relative compact chain has an absolute representative. -/
theorem compactPairRelativeChainProjection_surjective (n : ℕ) :
    Function.Surjective (compactPairRelativeChainProjection H P Q hP hi hB Y n) :=
  compactRelativeAbsoluteProjection_surjective P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule
    hB (pairBracket_atPoint P hP) Y.atPoint_action (atPoint_subpair_stable H P Q hi) n

/-- The relative compact differential is induced by the absolute chain boundary. -/
theorem compactPairRelativeChainProjection_boundary (n : ℕ) (w : Chains g Y.V (n + 1)) :
    let K := compactPairRelativeChainComplex H P Q hP hi hB Y
    (K.d (n + 1) n).hom (compactPairRelativeChainProjection H P Q hP hi hB Y (n + 1) w) =
      compactPairRelativeChainProjection H P Q hP hi hB Y n (boundary Y.action.toLinearMap b n w) := by
  simp only [compactPairRelativeChainComplex, compactRelativeChainComplex, ChainComplex.of_d]
  rfl


include hP hi hB hinc hder in
set_option maxHeartbeats 800000 in
/-- A linear section computes the compact pair boundary on exterior quotient representatives. -/
theorem compactPairExterior_projectedBoundary (hQ : Function.Surjective Q.inclusion)
    (s : (Aq) →ₗ[ℂ] g) (hs : ∀ x, q (s x) = x) (n : ℕ) (w : Chains Aq Y.V (n + 1))
    (x : (compactPairRelativeChainComplex H P Q hP hi hB Y).X (n + 1)) :
    letI := δA n
    letI := δA (n + 1)
    let K := compactPairRelativeChainComplex H P Q hP hi hB Y
    let E := compactPairExteriorEquiv H P Q hP hi hB hinc hder Y hQ
    E (n + 1) x = (CompactHecke.coinvariantRelations B (Chains Aq Y.V (n + 1))).mkQ w →
    E n ((K.d (n + 1) n).hom x) = (CompactHecke.coinvariantRelations B (Chains Aq Y.V n)).mkQ
      (boundary (Y.action.toLinearMap.comp s) (projectedBracket q s b) n w) := by
  let _ := δA n
  let _ := δA (n + 1)
  let E := compactPairExteriorEquiv H P Q hP hi hB hinc hder Y hQ
  dsimp only
  intro hx
  have h := compactRelativeExterior_boundary P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule
    (pairBracket_closed H) hB (pairBracket_atPoint P hP) Y.atPoint_action
    (atPoint_subpair_stable H P Q hi) (Cq) (quotientAdjoint_colinear H P Q hi hB)
    (quotientDiagonalFunctionals H P Q hP hi hB hinc hder Y hQ)
    (fun x y ↦ (lie_skew y x).symm) (pairChainAction_compatible P Y) (fun x y z ↦ leibniz_lie x y z)
    s hs n w
  let d := compactRelativeBoundary P.adjoint Y.coaction Y.action.toLinearMap b H.toSubmodule hB
    (pairBracket_atPoint P hP) Y.atPoint_action (atPoint_subpair_stable H P Q hi)
    (fun x y ↦ (lie_skew y x).symm) (pairChainAction_compatible P Y) (fun x y z ↦ leibniz_lie x y z) n
  let w' := (CompactHecke.coinvariantRelations B (Chains Aq Y.V (n + 1))).mkQ w
  have he : (E (n + 1)).symm w' = x :=
    (congrArg (E (n + 1)).symm hx.symm).trans ((E (n + 1)).symm_apply_apply x)
  change E n (d ((E (n + 1)).symm w')) = _ at h
  rw [he] at h
  simp only [compactPairRelativeChainComplex, compactRelativeChainComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact h

section Coefficients

universe v

variable {X X' : Representations.{v} P} (f : X ⟶ X')

local notation "f₀" => Representations.toComoduleHom (Representations.morphism_intertwines f)

set_option maxHeartbeats 700000 in
/-- The relative compact chain map induced by a morphism of joint modules. -/
def compactPairRelativeCoefficientChainMap :
    compactPairRelativeChainComplex H P Q hP hi hB X ⟶
      compactPairRelativeChainComplex H P Q hP hi hB X' :=
  compactRelativeCoefficientChainMap P.adjoint X.coaction X'.coaction
    X.action.toLinearMap X'.action.toLinearMap b H.toSubmodule hB (pairBracket_atPoint P hP)
    X.atPoint_action X'.atPoint_action (atPoint_subpair_stable H P Q hi) (f₀)
    (Representations.morphism_intertwines f).1 (fun x y ↦ (lie_skew y x).symm)
    (pairChainAction_compatible P X) (pairChainAction_compatible P X') (fun x y z ↦ leibniz_lie x y z)

set_option maxHeartbeats 700000 in
theorem compactPairRelativeCoefficientChainMap_projection (n : ℕ) (w : Chains g X.V n) :
    ((compactPairRelativeCoefficientChainMap H P Q hP hi hB f).f n).hom
      (compactPairRelativeChainProjection H P Q hP hi hB X n w) =
    compactPairRelativeChainProjection H P Q hP hi hB X' n
      (exteriorChainMap LinearMap.id (Representations.linearMap f) n w) :=
  compactRelativeCoefficientMap_projection P.adjoint X.coaction X'.coaction
    X.action.toLinearMap X'.action.toLinearMap b H.toSubmodule hB (pairBracket_atPoint P hP)
    X.atPoint_action X'.atPoint_action (atPoint_subpair_stable H P Q hi) (f₀)
    (Representations.morphism_intertwines f).1 n w

end Coefficients

end ClassicalFPP.LieCochain
