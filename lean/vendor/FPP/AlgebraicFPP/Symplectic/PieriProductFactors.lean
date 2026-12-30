import AlgebraicFPP.Symplectic.PieriProductCoordinates
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.CompactTypeInflation

/-! Rational tensor factors in the two prescribed general linear coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
    (C : UnitaryCompactCoordinates A₀ p q) (τ : CompactType A₀)

local notation "k[" r "]" => lemma47NativePointOfMatrixHom r

structure Factors where
  left : CompactType A[p]
  right : CompactType A[q]
  equiv : ((Fin left.dim → ℂ) ⊗[ℂ] (Fin right.dim → ℂ)) ≃ₗ[ℂ] (Fin τ.dim → ℂ)
  action : ∀ (g : G[p]) (h : G[q]) x y,
    atPoint (C.points.symm (g,h)).ofConv τ.action (equiv (x ⊗ₜ[ℂ] y)) =
      equiv (act left.action g x ⊗ₜ[ℂ] act right.action h y)

theorem factors_exist : Nonempty (Factors C τ) := by
  let φ := (productCoordinates C).toBialgHom
  let σ := corestrictCompactType φ.toCoalgHom (productCoordinates C).injective τ
  obtain ⟨L,R,f,hf⟩ := productCompactType_rational_tensor_isomorphism
    k[p] k[q] (points_separate p) (points_separate q) σ
  let X := productRationalTensor L.action R.action
  letI := X
  letI := σ.action
  refine ⟨⟨L,R,LinearEquiv.ofBijective f.toLinearMap hf,?_⟩⟩
  intro g h x y
  let k := productPointHom A[p] A[q] k[p] k[q] (g,h)
  have e := atPoint_natural k.ofConv f.toLinearMap f.map_coact (x ⊗ₜ[ℂ] y)
  change atPoint k.ofConv (corestrictRationalComodule φ.toCoalgHom τ.action)
    (f.toLinearMap (x ⊗ₜ[ℂ] y)) = f.toLinearMap
      (atPoint k.ofConv (productRationalTensor L.action R.action) (x ⊗ₜ[ℂ] y)) at e
  rw [pairCoordinate_corestrict_atPoint, productRationalTensor_atPoint] at e
  dsimp only [k,φ] at e
  rw [productPointHom_comp_inl, productPointHom_comp_inr, product_point C g h] at e
  exact e

end ClassicalFPP.UnitaryPieri
