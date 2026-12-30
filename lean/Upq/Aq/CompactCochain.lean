import AlgebraicFPP.UnitaryTangentIntertwiner
import ClassicalFPP.RelativeCompactFiniteMultiplicity
import ClassicalFPP.FullTangentRationalGKModule
import ClassicalFPP.RelativePairCoefficients
import Upq.Aq.CompactTangent
import ClassicalFPP.ZuckermanLieRestrictionAdjoint

/-! # A nonzero derived compact multiplicity yields a nonzero relative cochain -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq.CompactRelative
open LieCochain
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates B g) [Rp : P.Presentation]

/-! ## The infinitesimal equivariance required of a nonzero relative cochain -/

def Admits (H : LieSubalgebra ℂ g) (T V : Representations.{0} P) (n : ℕ) : Prop :=
  ∃ f : (↥(⋀[ℂ]^n (g ⧸ H.toSubmodule)) ⊗[ℂ] T.V) →ₗ[ℂ] V.V, f ≠ 0 ∧
    ∀ (x : H) v t, V.action x.val (f (v ⊗ₜ[ℂ] t)) =
      f (relativeExteriorAction H n x v ⊗ₜ[ℂ] t) + f (v ⊗ₜ[ℂ] T.action x.val t)

end Upq.Aq.CompactRelative

namespace Upq.Aq
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix CategoryTheory
attribute [local instance] AlgHom.convGroup
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

/-! ## A finite-dimensional compact pair module attached to an occurrence -/

namespace Rows
variable (G : UnitaryPair p q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

def Realizes (τ : CompactType G.A₀) (W : Representations.{0} (pair G)) : Prop :=
  ∃ L : (Fin τ.dim → ℂ) →ₗ[ℂ] W.V, Function.Surjective L ∧
    ∀ (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) v, W.action ((pair G).inclusion D) (L v) =
      L (LinearMap.tensorComponent (tangentFunctional (𝒜) D) (τ.action.coact v))

theorem Realizes.finite {G : UnitaryPair p q} {τ : CompactType G.A₀}
    {W : Representations.{0} (pair G)} (h : Realizes G τ W) : FiniteDimensional ℂ W.V := by
  obtain ⟨L,hL,_⟩ := h
  exact FiniteDimensional.of_surjective L hL

theorem tangent_realizes (τ : CompactType G.A₀) : Realizes G τ (τ.tangentObject G.pair) := by
  exact ⟨LinearMap.id, Function.surjective_id,
    UnitaryMatrixCoordinates.tangentObject_action (P := G.pair) τ⟩

end Rows

section
/-! ## Relative cochains for a compact type of a derived functor module -/

open Rows
namespace Parabolic
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (P : Parabolic G J)

local notation:max "E" j:arg => ⋀[ℂ]^j P.N.stage.compactDirections
local notation:max "C" c:arg => corestrictRationalComodule P.N.compact.coordinate.toCoalgHom c

set_option maxHeartbeats 800000

/-- Infinitesimal action on the tensor entering FPP's compact cochains. -/
theorem cochain_action (T : Representations.{0} (Rows.pair G)) (j : ℕ)
    (D : AlgebraicGroupLieAlgebra ℂ P.B) (a : E j) (u : T.V) :
    letI := P.N.stage.exteriorCompact j
    letI := C T.coaction
    letI := tensor ℂ P.B (E j) T.V
    coactComponent (tangentFunctional P.B D) (a ⊗ₜ[ℂ] u) =
      LieCochain.relativeExteriorAction P.compactLevi j (P.compactLeviPair.inclusion D) a ⊗ₜ[ℂ] u +
        a ⊗ₜ[ℂ] T.action (P.N.stage.compactTangent D) u := by
  let U := Representations.restrictCompact P.compactRestriction T
  have h := U.differential D
  rw [show U.coaction = C T.coaction from Representations.restrictCompact_coaction _ _] at h
  let := P.N.stage.exteriorCompact j
  let := C T.coaction
  let := tensor ℂ P.B (E j) T.V
  rw [differential_tensor,← h]
  exact congrArg (fun w ↦ w ⊗ₜ[ℂ] u + a ⊗ₜ[ℂ] T.action (P.N.stage.compactTangent D) u)
    (LinearMap.congr_fun (P.N.stage.exteriorCompact_action j D) a)

theorem admits_of_hom (T : Representations.{0} (Rows.pair G)) (V : Representations.{0} P.N.ambientPair)
    (j : ℕ) (h :
      letI := P.N.stage.exteriorCompact j
      letI := C T.coaction
      letI := tensor ℂ P.B (E j) T.V
      letI := V.coaction
      Nontrivial (Hom ℂ P.B ((E j) ⊗[ℂ] T.V) V.V)) :
    CompactRelative.Admits P.compactAtLevi P.compactLevi
      (Representations.restrictCompact P.compactRestriction T)
      (P.N.stage.restrictAmbientToCompact.obj V) j := by
  let := P.N.stage.exteriorCompact j
  let := C T.coaction
  let := tensor ℂ P.B (E j) T.V
  let := V.coaction
  obtain ⟨f,hf⟩ := exists_ne (0 : Hom ℂ P.B ((E j) ⊗[ℂ] T.V) V.V)
  refine ⟨f.toLinearMap, fun he ↦ hf (Hom.toLinearMap_injective he), ?_⟩
  intro x a t
  change E j at a
  change T.V at t
  obtain ⟨D,rfl⟩ := P.compactLevi_full x
  have hh := differential_natural D f (a ⊗ₜ[ℂ] t)
  rw [P.cochain_action T j D a t,map_add] at hh
  exact (congrArg (fun x ↦ V.action x (f (a ⊗ₜ[ℂ] t))) (P.N.stage.compactTangent_val D)).trans
    ((LinearMap.congr_fun (V.differential D) _).trans hh)

theorem compact_finite (G : UnitaryPair p q) : FiniteDimensional ℂ (compactLie G) :=
  (Rows.presentation G).pair.finite

set_option maxHeartbeats 1300000 in
theorem cochain {X : Representations.{0} G.pair} {μ : Dominant p q}
    {Z : Representations.{0} P.pair} {n : ℕ}
    (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket n).obj Z) (ho : G.Occurs X μ) :
    ∃ W : Representations.{0} (Rows.pair G), Realizes G (G.rep μ) W ∧
      CompactRelative.Admits P.compactAtLevi P.compactLevi
        (Representations.restrictCompact P.compactRestriction W)
        (P.N.stage.restrictAmbientToCompact.obj (P.N.normalizedCoinductionFunctor.obj Z)) n := by
  let τ := G.rep μ
  let T := τ.tangentObject G.pair
  let U := P.N.normalizedInflationFunctor.obj Z
  let Y := P.N.stage.induced n U
  refine ⟨T,tangent_realizes G τ,P.admits_of_hom T _ n ?_⟩
  rw [show T.coaction = τ.action from τ.tangentObject_coaction G.pair]
  let := τ.action
  let := Y.coaction
  let := P.N.stage.exteriorCompact n
  let := corestrictRationalComodule P.N.compact.coordinate.toCoalgHom τ.action
  let := tensor ℂ P.B (E n) (Fin τ.dim → ℂ)
  let := (P.N.stage.coinduction.obj U).coaction
  change X ≅ Y at e
  obtain ⟨f,hf⟩ := (leviType_occurs_pairIso_iff e ⟨τ.dim,τ.action,τ.simple⟩).mp ho
  obtain ⟨F,hF⟩ := P.N.stage.compact_embedding U n τ.action
  exact nontrivial_of_ne (F f) (F 0) (hF.ne fun h ↦ hf (congrArg Hom.toLinearMap h))

end Parabolic
end

end Upq.Aq

end
