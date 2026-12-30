import ClassicalFPP.CartanNoncompactCoaction
import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.CompactParabolicComodules

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "C" => P.k.comap Q.u.incl
local notation "V" => Q.noncompactRadicalSubspace
local notation "cC" => Q.compactRadicalComodule hC hB

private theorem ambient_point_restriction (p : B →ₐ[ℂ] ℂ) (x : 𝔤) :
    atPoint p Q.ambientPair.adjoint x =
      atPoint (p.comp Q.restriction.toAlgHom) P.adjoint x := by
  let _ := P.adjoint
  change LinearMap.tensorComponent p.toLinearMap (Q.ambientPair.adjoint.coact x) = _
  rw [Q.ambient_adjoint, corestrict_coact_apply, LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

include hC in
private theorem noncompact_radical_point_mem (p : B →ₐ[ℂ] ℂ) {x : Q.u}
    (hx : x ∈ V) : atPoint p Q.radicalCoaction x ∈ V := by
  have he := atPoint_natural p Q.u.incl.toLinearMap Q.radical_adjoint x
  change atPoint p Q.ambientPair.adjoint (x : 𝔤) = (atPoint p Q.radicalCoaction x : 𝔤) at he
  change (atPoint p Q.radicalCoaction x : 𝔤) ∈ P.p
  rw [← he, Q.ambient_point_restriction]
  exact P.noncompact_atPoint_mem hC _ hx

/-- The noncompact radical is a rational compact Levi subcomodule of the actual radical. -/
def noncompactRadicalSubcomodule :
    letI := Q.radicalCoaction
    TauCeti.Subcomodule ℂ B Q.u :=
  subcomoduleOfAlgebraicPoints hB Q.radicalCoaction (V)
    (fun p _ hx ↦ Q.noncompact_radical_point_mem hC p hx)

/-- The restricted rational Levi coaction on the actual noncompact radical. -/
abbrev noncompactRadicalCoaction : TauCeti.Comodule ℂ B (V) :=
  letI := Q.radicalCoaction
  (Q.noncompactRadicalSubcomodule hC hB).instComodule

local notation "cV" => Q.noncompactRadicalCoaction hC hB

theorem noncompactRadicalCoaction_inclusion :
    (V).subtype.rTensor B ∘ₗ (cV).coact = Q.radicalCoaction.coact ∘ₗ (V).subtype :=
  letI := Q.radicalCoaction
  (TauCeti.Subcomodule.subtype (Q.noncompactRadicalSubcomodule hC hB)).map_coact

/-- The positive compact radical inclusion is rational as an inclusion into the radical. -/
theorem compactRadicalComodule_radical_inclusion :
    (C).incl.toLinearMap.rTensor B ∘ₗ (cC).coact =
      Q.radicalCoaction.coact ∘ₗ (C).incl.toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p x
  apply Subtype.ext
  have hx := atPoint_natural p Q.compactRadicalCompactIncl.toLinearMap
    (Q.compactRadicalComodule_inclusion hC hB) x
  have hk := atPoint_natural p P.k.incl.toLinearMap
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactRadicalCompactIncl x)
  have hu := atPoint_natural p Q.u.incl.toLinearMap Q.radical_adjoint (x : Q.u)
  exact (congrArg P.k.incl hx).symm.trans (hk.symm.trans hu)

/-- Addition intertwines the actual radical action and its compact and noncompact summands. -/
theorem radicalCartanEquiv_atPoint (p : B →ₐ[ℂ] ℂ) (x : C) (y : V) :
    atPoint p Q.radicalCoaction (Q.radicalCartanEquiv (x, y)) =
      Q.radicalCartanEquiv (atPoint p (cC) x, atPoint p (cV) y) := by
  change atPoint p Q.radicalCoaction ((x : Q.u) + (y : Q.u)) = _
  rw [map_add]
  exact congrArg₂ (· + ·)
    (atPoint_natural p (C).incl.toLinearMap (Q.compactRadicalComodule_radical_inclusion hC hB) x)
    (atPoint_natural p (V).subtype (Q.noncompactRadicalCoaction_inclusion hC hB) y)

/-- The radical determinant splits into its compact and noncompact determinants. -/
theorem radical_det_eq_compact_mul_noncompact (p : B →ₐ[ℂ] ℂ) :
    (atPoint p Q.radicalCoaction).det = (atPoint p (cC)).det * (atPoint p (cV)).det := by
  let a := atPoint p Q.radicalCoaction
  let d := LinearMap.prodMap (atPoint p (cC)) (atPoint p (cV))
  let e := Q.radicalCartanEquiv
  have he : e.toLinearMap.comp (d.comp e.symm.toLinearMap) = a := by
    apply LinearMap.ext
    intro z
    have ht := Q.radicalCartanEquiv_atPoint hC hB p (e.symm z).1 (e.symm z).2
    change a (e (e.symm z)) = e (d (e.symm z)) at ht
    rw [e.apply_symm_apply] at ht
    exact ht.symm
  calc
    a.det = d.det := by rw [← he, LinearMap.det_conj]
    _ = _ := LinearMap.det_prodMap _ _

/-- The actual ambient Levi point action is the restriction of the original compact action. -/
theorem ambient_atPoint_restriction (p : B →ₐ[ℂ] ℂ) (x : 𝔤) :
    atPoint p Q.ambientPair.adjoint x = atPoint (p.comp Q.restriction.toAlgHom) P.adjoint x :=
  Q.ambient_point_restriction p x

end ClassicalFPP.ProperThetaStableParabolic
