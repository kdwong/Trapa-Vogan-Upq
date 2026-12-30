import ClassicalFPP.RationalFirstLevel
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! The compact subgroup and the invariant norm in Theorem 1.1. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP

section Norm

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}

/-- The compact Cartan subalgebra is defined over the compact real form.
The norm on its dual is induced by the negative Killing form of the ambient
Lie algebra, up to a single positive factor. -/
def CompactWeightData.HasKillingNorm (D : CompactWeightData P) : Prop :=
  (∀ H : D.h, ∃ H' : D.h, (H'.val.val : ℂ ⊗[ℝ] g₀) =
    complexificationConjugation g₀ H.val.val) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ μ : Module.Dual ℂ D.h, ∃ H : D.h,
    (∀ T : D.h, μ T = killingForm ℂ (ℂ ⊗[ℝ] g₀) H.val.val T.val.val) ∧
    D.weightForm μ μ =
      -c * (killingForm ℂ (ℂ ⊗[ℝ] g₀) H.val.val (complexificationConjugation g₀ H.val.val)).re

end Norm

namespace ClassicalLinearRealGroup

variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A

/-- Differentiate a real regular function at the identity and extend scalars. -/
def differential (a : A) : (ℂ ⊗[ℝ] 𝔤₀) →ₗ[ℂ] ℂ :=
  let d : 𝔤₀ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ Coalgebra.counit (R := ℝ) (X.val a)
      map_add' := fun X Y ↦ map_add (Coalgebra.counit (R := ℝ)) (X.val a) (Y.val a)
      map_smul' := fun r X ↦ map_smul (Coalgebra.counit (R := ℝ)) r (X.val a) }
  (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap.comp (d.baseChange ℂ)

/-- Pullback by conjugation by a real point. -/
def conjugateFunction (x : WithConv (A →ₐ[ℝ] ℝ)) : A →ₐ[ℝ] A :=
  let c := fun y : WithConv (A →ₐ[ℝ] ℝ) ↦ toConv ((Algebra.ofId ℝ A).comp y.ofConv)
  (c x * toConv (AlgHom.id ℝ A) * c x⁻¹).ofConv

/-- The real points are given the topology of evaluation on regular functions. -/
def pointSet (L : Set (WithConv (A →ₐ[ℝ] ℝ))) : Set (A → ℝ) :=
  (fun x : WithConv (A →ₐ[ℝ] ℝ) ↦ fun a : A ↦ x.ofConv a) '' L

/-- The image of the compact subgroup is connected and compact, and is maximal
among connected compact subgroups of the group of real points. -/
def IsMaximalCompact (r : A →ₐc[ℝ] K) : Prop :=
  let E := Set.range (fun k : K →ₐ[ℝ] ℝ ↦ toConv (k.comp r.toAlgHom))
  IsCompact (pointSet E) ∧ IsConnected (pointSet E) ∧
    ∀ L : Subgroup (WithConv (A →ₐ[ℝ] ℝ)), E ⊆ L →
      IsCompact (pointSet (A := A) (L : Set _)) → IsConnected (pointSet (A := A) (L : Set _)) → (L : Set _) ⊆ E

/-- The coordinate ring of the given real compact subgroup is the quotient by
its vanishing ideal. In particular, elements of that ring are functions on
the compact group. -/
def IsCoordinateRestriction (r : A →ₐc[ℝ] K) : Prop :=
  Function.Surjective r ∧
    ∀ a : A, (∀ k : K →ₐ[ℝ] ℝ, k (r a) = 0) → r a = 0

variable [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] (G : ClassicalLinearRealGroup A)

/-- Compatibility with a maximal compact subgroup of the identity component.
The quotient map on coordinate rings gives the prescribed Lie inclusion at
the identity. Conjugation by each real compact point gives the prescribed
adjoint representation. -/
def HasCompactPair :
    letI := G.simple
    CartanPair K 𝔤₀ → Prop :=
  letI := G.simple
  fun P ↦ ∃ r : A →ₐc[ℝ] K, IsCoordinateRestriction r ∧ IsMaximalCompact r ∧
    (∀ (Z : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] K)) (a : A),
      differential a (P.inclusion Z) =
        tangentFunctional (ℂ ⊗[ℝ] K) Z (1 ⊗ₜ[ℝ] r a)) ∧
    letI := P.adjoint
    ∀ (k : K →ₐ[ℝ] ℝ) (X : ℂ ⊗[ℝ] 𝔤₀) (a : A),
      differential a (TauCeti.Comodule.coactComponent (complexPoint K k).toLinearMap X) =
        differential (conjugateFunction (toConv (k.comp r.toAlgHom)) a) X

end ClassicalLinearRealGroup
end ClassicalFPP
