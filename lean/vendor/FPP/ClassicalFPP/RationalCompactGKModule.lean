import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.LieSubpairCovariance
import ClassicalFPP.RationalFirstLevel

noncomputable section

open CategoryTheory LieAlgebra LieModule TauCeti.Comodule WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Differentiation intertwines algebraic point conjugation on every
rational representation, without a finite-dimensionality hypothesis. -/
theorem lieAction_conjugate_atPoint {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
    letI := c
    lieAction V (conjugateTangent p D) (atPoint p.ofConv c v) =
      atPoint p.ofConv c (lieAction V D v) := by
  letI := c
  let ρ := CompactHecke.comoduleAction (C := B) V
  have h := (congrArg ρ (tangentFunctional_conjugateTangent p D)).trans
    ((ρ.map_mul _ _).trans (congrArg (· * ρ (toConv (p⁻¹).ofConv.toLinearMap)) (ρ.map_mul _ _)))
  have he := LinearMap.congr_fun h (atPoint p.ofConv c v)
  change lieAction V (conjugateTangent p D) (atPoint p.ofConv c v) =
    atPoint p.ofConv c (lieAction V D
      (atPoint (p⁻¹).ofConv c (atPoint p.ofConv c v))) at he
  rw [← atPoint_convMul c p⁻¹ p, inv_mul_cancel, atPoint_convOne] at he
  exact he

universe w

/-- Differentiation along an equivariant inverse of the compact Lie inclusion. -/
def ofTangentEquiv {B g : Type*} {V : Type w} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
    (P : GKCoordinates B g) [P.Presentation] (hB : AlgebraicPointsSeparate B)
    (e : g ≃ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ D, e (P.inclusion D) = D)
    (he : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (Y : g),
      e (atPoint p.ofConv P.adjoint Y) = conjugateTangent p (e Y))
    (c : TauCeti.Comodule ℂ B V) : Representations.{w} P := by
  letI := c
  let a := (lieAction V).comp e.toLieHom
  refine Representations.ofCoaction (ModuleCat.of ℂ V) a c ?_ ?_
  · intro D
    exact congrArg (lieAction V) (hd D)
  · letI := P.adjoint
    letI := tensor ℂ B g V
    refine ⟨⟨TensorProduct.lift a.toLinearMap, ?_⟩, rfl⟩
    apply colinear_of_algebraicPoints hB
    intro p w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add w z hw hz => simp only [map_add, hw, hz]
    | tmul Y v =>
      rw [atPoint_tensor]
      change lieAction V (e (atPoint p P.adjoint Y)) (atPoint p c v) =
        atPoint p c (lieAction V (e Y) v)
      rw [he (toConv p) Y]
      exact lieAction_conjugate_atPoint c (toConv p) (e Y) v

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)

local notation "A" => ℂ ⊗[ℝ] A₀

/-- The original compact Lie algebra identified with its algebraic tangent
Lie algebra through the prescribed faithful inclusion. -/
def compactTangentEquiv : P.k ≃ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ (A) :=
  (LieEquiv.ofEq P.k P.inclusion.range
    (congrArg SetLike.coe P.range_eq_fixed.symm)).trans
      (LieEquiv.ofInjective P.inclusion P.injective_inclusion).symm

theorem compactTangentEquiv_inclusion (Y : P.k) :
    P.inclusion (P.compactTangentEquiv Y) = Y.val :=
  congrArg Subtype.val
    ((LieEquiv.ofInjective P.inclusion P.injective_inclusion).apply_symm_apply _)

variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

include hA

theorem compactTangentEquiv_pairInclusion (D : AlgebraicGroupLieAlgebra ℂ (A)) :
    P.compactTangentEquiv ((P.compactLiePair hA).inclusion D) = D := by
  apply P.injective_inclusion
  exact (P.compactTangentEquiv_inclusion _).trans
    (DFunLike.congr_fun (P.compactLiePair_inclusion hA) D)

theorem pairInclusion_compactTangentEquiv (Y : P.k) :
    (P.compactLiePair hA).inclusion (P.compactTangentEquiv Y) = Y :=
  P.compactTangentEquiv.injective (P.compactTangentEquiv_pairInclusion hA _)

/-- The same tangent identification intertwines the original compact
adjoint point action with tangent conjugation. -/
theorem compactTangentEquiv_atPoint (p : WithConv (A →ₐ[ℂ] ℂ)) (Y : P.k) :
    P.compactTangentEquiv (atPoint p.ofConv (P.compactLiePair hA).adjoint Y) =
      conjugateTangent p (P.compactTangentEquiv Y) := by
  have h := GKCoordinates.subpair_inclusion_conjugateTangent
    (P := P.pairCoordinates) (Q := P.compactLiePair hA)
    P.k.incl Subtype.val_injective (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA)
    (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g₀))) p (P.compactTangentEquiv Y)
  rw [P.pairInclusion_compactTangentEquiv hA Y] at h
  exact (congrArg P.compactTangentEquiv h).trans (P.compactTangentEquiv_pairInclusion hA _)

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V)

/-- The compact Lie action differentiated from the original rational coaction. -/
def compactRationalAction : P.k →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := c
  (lieAction V).comp P.compactTangentEquiv.toLieHom

variable [P.pairCoordinates.Presentation]

/-- The original rational representation, regarded as a module for its
full compact algebraic pair on the identical vector space. -/
def compactRationalModule : Representations.{v} (P.compactLiePair hA) :=
  ofTangentEquiv (P.compactLiePair hA) hA P.compactTangentEquiv
    (P.compactTangentEquiv_pairInclusion hA) (P.compactTangentEquiv_atPoint hA) c

@[simp] theorem compactRationalModule_coaction :
    (P.compactRationalModule hA c).coaction = c :=
  (inferInstance : (P.compactLiePair hA).Presentation).action_injective
    (Representations.action_coaction (P.compactRationalModule hA c))

/-- The canonical compact joint module attached to an original compact type. -/
abbrev compactTypeGKModule (τ : CompactType A₀) : Representations.{0} (P.compactLiePair hA) :=
  P.compactRationalModule hA τ.action

theorem compactTypeGKModule_irreducible (τ : CompactType A₀) :
    (P.compactTypeGKModule hA τ).IsIrreducible := by
  unfold Representations.IsIrreducible compactTypeGKModule
  rw [compactRationalModule_coaction]
  exact ⟨τ.simple.1, fun S _ ↦ τ.simple.2 S⟩

/-- The original highest-weight definition is exactly the highest-vector
condition in the canonical compact joint module. -/
theorem compactTypeGKModule_highest_iff (D : CompactWeightData P)
    (τ : CompactType A₀) (μ : Module.Dual ℂ D.h) :
    D.IsHighestWeight τ μ ↔
      ∃ w : Fin τ.dim → ℂ, w ≠ 0 ∧
        (∀ H : D.h, (P.compactTypeGKModule hA τ).action (H : P.k) w = μ H • w) ∧
        ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
          (P.compactTypeGKModule hA τ).action (Y : P.k) w = 0 := Iff.rfl

end ClassicalFPP.CartanPair
