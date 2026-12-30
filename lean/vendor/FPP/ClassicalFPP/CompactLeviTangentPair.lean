import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.RationalTangent

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The differentiated compact Levi group, as a subalgebra of the ambient compact Lie algebra. -/
def compactLeviTangent (hC : AlgebraicPointsSeparate Coord) : LieSubalgebra ℂ P.k :=
  (Q.compactLieAtLeviGroup hC).inclusion.range

private theorem compactLeviTangent_atPoint_mem (hC : AlgebraicPointsSeparate Coord)
    (p : B →ₐ[ℂ] ℂ) {x : P.k} (hx : x ∈ Q.compactLeviTangent hC) :
    atPoint p (Q.compactLieAtLeviGroup hC).adjoint x ∈ Q.compactLeviTangent hC := by
  obtain ⟨D, rfl⟩ := hx
  let ι := (Q.compactLieAtLeviGroup hC).inclusion
  let j := P.k.incl.toLinearMap
  have hj (d : AlgebraicGroupLieAlgebra ℂ B) : j (ι d) = Q.ambientPair.inclusion d :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) d
  refine ⟨conjugateTangent (toConv p) D, Subtype.ext ?_⟩
  change j (ι (conjugateTangent (toConv p) D)) =
    j (atPoint p (Q.compactLieAtLeviGroup hC).adjoint (ι D))
  calc
    _ = Q.ambientPair.inclusion (conjugateTangent (toConv p) D) := hj _
    _ = atPoint p Q.ambientPair.adjoint (Q.ambientPair.inclusion D) :=
      (Q.ambientPair.inclusion_conjugateTangent Q.ambient_preservesBracket
        Q.ambient_adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (toConv p) D).symm
    _ = atPoint p Q.ambientPair.adjoint (j (ι D)) := congrArg _ (hj D).symm
    _ = _ := atPoint_natural p j (Q.compactLieAtLeviGroup_adjoint hC) (ι D)

private def compactLeviTangentSubcomodule (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) :
    letI := (Q.compactLieAtLeviGroup hC).adjoint
    TauCeti.Subcomodule ℂ B P.k :=
  subcomoduleOfAlgebraicPoints hB (Q.compactLieAtLeviGroup hC).adjoint
    (Q.compactLeviTangent hC).toSubmodule (fun p _ hx ↦ Q.compactLeviTangent_atPoint_mem hC p hx)

/-- The compact Levi Lie algebra with its own compact group. -/
def compactLeviTangentPair (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) : GKCoordinates B (Q.compactLeviTangent hC) where
  inclusion := (Q.compactLieAtLeviGroup hC).inclusion.rangeRestrict
  adjoint :=
    let _ := (Q.compactLieAtLeviGroup hC).adjoint
    TauCeti.Subcomodule.instComodule (Q.compactLeviTangentSubcomodule hC hB)

theorem compactLeviTangentPair_full (hC : AlgebraicPointsSeparate Coord) (hB : AlgebraicPointsSeparate B) :
    Function.Surjective (Q.compactLeviTangentPair hC hB).inclusion :=
  (Q.compactLieAtLeviGroup hC).inclusion.surjective_rangeRestrict

theorem compactLeviTangentPair_inclusion (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) :
    (Q.compactLeviTangent hC).incl.comp (Q.compactLeviTangentPair hC hB).inclusion =
      (Q.compactLieAtLeviGroup hC).inclusion := by
  apply LieHom.ext
  intro D
  rfl

theorem compactLeviTangentPair_adjoint (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) :
    ((Q.compactLeviTangent hC).incl.toLinearMap.rTensor B).comp (Q.compactLeviTangentPair hC hB).adjoint.coact =
      (Q.compactLieAtLeviGroup hC).adjoint.coact.comp (Q.compactLeviTangent hC).incl.toLinearMap :=
  let _ := (Q.compactLieAtLeviGroup hC).adjoint
  (TauCeti.Subcomodule.subtype (Q.compactLeviTangentSubcomodule hC hB)).map_coact

/-- The differentiated adjoint action for the compact-Lie pair with the compact Levi group. -/
theorem compactLieAtLeviGroup_adjoint_differential (hC : AlgebraicPointsSeparate Coord)
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : P.k) :
    LinearMap.tensorComponent (tangentFunctional B D) ((Q.compactLieAtLeviGroup hC).adjoint.coact x) =
      ⁅(Q.compactLieAtLeviGroup hC).inclusion D, x⁆ := by
  let _ := (Q.compactLieAtLeviGroup hC).adjoint
  let _ := Q.ambientPair.adjoint
  let j : TauCeti.Comodule.Hom ℂ B P.k 𝔤 :=
    ⟨P.k.incl.toLinearMap, Q.compactLieAtLeviGroup_adjoint hC⟩
  apply Subtype.ext
  have h := (differential_natural D j x).symm
  have he := Q.ambient_adjoint_differential D (j x)
  have hz := DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D
  exact h.trans (he.trans (congrArg (fun z ↦ ⁅z, j x⁆) hz.symm))

instance compactLeviTangentPresentation (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) [R : (Q.compactLieAtLeviGroup hC).Presentation] :
    (Q.compactLeviTangentPair hC hB).Presentation :=
  R.subalgebra _ (Q.compactLeviTangentPair_inclusion hC hB)
    (Q.compactLeviTangentPair_adjoint hC hB)

end ClassicalFPP.ProperThetaStableParabolic
