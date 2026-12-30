import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.ParabolicInductionComparison

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C)]
  (P : GKCoordinates B g) (Q : GKCoordinates C h)
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)
  (hC : AlgebraicPointsSeparate C)
  (hconn : ∀ e : C, e * e = e → e = 0 ∨ e = 1)
  (hP : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
    LinearMap.tensorComponent (tangentFunctional B D) (P.adjoint.coact x) = ⁅P.inclusion D, x⁆)
  (hQ : ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : h),
    LinearMap.tensorComponent (tangentFunctional C D) (Q.adjoint.coact x) = ⁅Q.inclusion D, x⁆)
  (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))

omit [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C)] in
theorem coordinateTangentMap_injective_of_surjective
    (f : B →ₐc[ℂ] C) (hf : Function.Surjective f) :
    Function.Injective (coordinateTangentMap f) := by
  intro D E h
  apply tangentFunctional_injective
  ext b
  obtain ⟨a, rfl⟩ := hf b
  exact (LinearMap.congr_fun (coordinateTangentMap_functional f D) a).symm.trans
    ((congrArg (fun Z ↦ tangentFunctional B Z a) h).trans
      (LinearMap.congr_fun (coordinateTangentMap_functional f E) a))

include hC hconn hP hQ hinc in
/-- For a connected compact algebraic group, the tangent square determines adjoint compatibility. -/
theorem pairCoordinate_adjoint_of_connected (k : C →ₐ[ℂ] ℂ) (z : h) :
    j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z) := by
  letI := Q.adjoint
  letI := corestrictRationalComodule φ.toCoalgHom P.adjoint
  have hf := colinear_of_lieIntertwining_of_connected hC hconn j.toLinearMap (by
    intro D x
    change j (LinearMap.tensorComponent (tangentFunctional C D) (Q.adjoint.coact x)) =
      LinearMap.tensorComponent (tangentFunctional C D)
        (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap (P.adjoint.coact (j x)))
    rw [hQ, LinearMap.tensorComponent_map, LinearMap.id_apply,
      ← coordinateTangentMap_functional, hP, ← hinc]
    exact j.map_lie _ _)
  exact (atPoint_natural k j.toLinearMap hf z).symm.trans
    (pairCoordinate_corestrict_atPoint φ P.adjoint k (j z))

end ClassicalFPP.SectionFour

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The differentiated rational Levi adjoint action is its Lie bracket. -/
theorem levi_adjoint_differential (D : AlgebraicGroupLieAlgebra ℂ B) (x : Q.l) :
    LinearMap.tensorComponent (tangentFunctional B D) (Q.leviPair.adjoint.coact x) =
      ⁅Q.leviPair.inclusion D, x⁆ := by
  apply Subtype.val_injective
  letI := Q.leviPair.adjoint
  letI := Q.ambientPair.adjoint
  let f : Hom ℂ B Q.l (ℂ ⊗[ℝ] g₀) := ⟨Q.l.incl.toLinearMap, Q.levi_adjoint⟩
  have he := differential_natural D f x
  have hx := Q.ambient_adjoint_differential D (x : ℂ ⊗[ℝ] g₀)
  have hinc := DFunLike.congr_fun Q.levi_inclusion D
  exact he.symm.trans (hx.trans
    ((congrArg (fun y : ℂ ⊗[ℝ] g₀ ↦ ⁅y, (x : ℂ ⊗[ℝ] g₀)⁆) hinc).symm.trans
      (LieHom.map_lie Q.l.incl _ _).symm))

end ClassicalFPP.ProperThetaStableParabolic
