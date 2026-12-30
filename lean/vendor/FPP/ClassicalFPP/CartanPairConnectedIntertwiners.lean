import ClassicalFPP.RationalConnectedIntertwiners

noncomputable section
open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)
  (hA : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V]
  [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) W]

include P hA hconn

/-- Lie intertwining implies rational equivariance for the connected
original compact group of any Cartan pair. -/
theorem colinear_of_compactTangentIntertwining (f : V →ₗ[ℂ] W)
    (hf : ∀ D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀), ∀ v,
      f (RationalComodule.lieAction V D v) = RationalComodule.lieAction W D (f v)) :
    (f.rTensor (ℂ ⊗[ℝ] A₀)).comp (TauCeti.Comodule.coact (R := ℂ) (C := ℂ ⊗[ℝ] A₀)) =
      (TauCeti.Comodule.coact (R := ℂ) (C := ℂ ⊗[ℝ] A₀)).comp f := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact RationalComodule.colinear_of_lieIntertwining_of_connected hA hconn f hf

end ClassicalFPP.CartanPair
