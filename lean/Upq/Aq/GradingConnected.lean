import Upq.Aq.BlockPoints
import Upq.Connected
import AlgebraicFPP.UnitaryCompactUnits
import AlgebraicFPP.Symplectic.UnitaryRealRestrictions
import ClassicalFPP.CompactGradingCentralizer
import ClassicalFPP.QuotientCoordinateConjugation
import ClassicalFPP.SectionTenHaarPositive
import ClassicalFPP.SectionTenQuotientReductive

/-! # The compact Levi as the centralizer of the block grading -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule WithConv Matrix
open ClassicalFPP.SectionSix ClassicalFPP.SectionTen ClassicalFPP.CompactHecke
open scoped Classical TensorProduct ComplexConjugate
namespace Upq.Aq
attribute [local instance] AlgHom.convGroup
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {G : UnitaryPair p q}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
local notation "V" => Fin (p+q) → ℂ

set_option maxHeartbeats 1050000 in
/-- The centralizer of the diagonal with entries the block indices is connected. -/
theorem grading_connected {m : ℕ} (u : Fin (p+q) → Fin m) (r : (𝒜) →ₐc[ℂ] B)
    (hr : Function.Surjective r)
    (hk : RingHom.ker r.toAlgHom.toRingHom =
      Ideal.span {f | ∃ i j, u i ≠ u j ∧ f = G.coords.compactCoordinateMatrix i j})
    (e : B) (he : e * e = e) : e = 0 ∨ e = 1 := by
  let := Layout.finite_type G
  let := unitaryCoordinateDefiningRepresentation G.coords
  let w (i : Fin (p+q)) : ℂ := (u i).val
  obtain ⟨D,hD⟩ := (G.coords.compactMatrixMap_range (diagonal w)).mpr (by
    intro i j hij
    exact diagonal_apply_ne _ (fun h ↦ hij (congrArg (UnitarySection.row p q) h)))
  have ht (X : AlgebraicGroupLieAlgebra ℂ (𝒜)) :
      LinearMap.toMatrixAlgEquiv' (lieAction (V) X) = G.coords.compactMatrixMap X :=
    unitaryCoordinateDefiningRepresentation_tangent G.coords X
  have hi : Function.Injective (lieAction (B := 𝒜) (V)) := by
    intro X Y h
    apply G.coords.compactMatrixMap_injective
    rw [← ht,← ht,h]
  have hd := (ht D).trans hD
  have hs : (⨆ z : ℂ, (lieAction (V) D).eigenspace z) = ⊤ := by
    rw [show lieAction (V) D = (diagonal w).toLin' from
      LinearMap.toMatrixAlgEquiv'.eq_symm_apply.mpr hd]
    exact Matrix.iSup_eigenspace_toLin'_diagonal_eq_top w
  let I := TauCeti.HopfIdeal.kerOfSurjective r hr
  have hI (k : (𝒜) →ₐ[ℂ] ℂ) : I.toIdeal ≤ RingHom.ker k.toRingHom ↔
      Commute (atPoint k (unitaryCoordinateDefiningRepresentation G.coords)) (lieAction (V) D) := by
    have hw (i j) : w i = w j ↔ u i = u j := by simp [w,Fin.ext_iff]
    have hk : I.toIdeal = matrixCentralizerIdeal G.coords.compactCoordinateMatrix (diagonal w) := by
      change RingHom.ker r.toAlgHom.toRingHom = _
      rw [hk,centralizer_diagonal_ideal]
      simp only [ne_eq,hw]
    rw [hk,matrixCentralizerIdeal_le_ker_iff _ _ k,
      ← commute_map_iff LinearMap.toMatrixAlgEquiv'.injective,
      unitaryCoordinateDefiningRepresentation_point,hd]
    rfl
  let F := Ideal.quotientKerAlgEquivOfSurjective (f := r.toAlgHom) hr
  have h := finiteSemisimpleCentralizerConnected (𝒜) (V) (CompactProduct.connectedPair G)
    (unitaryCoordinateDefiningRepresentation G.coords) D I hi hs hI (F.symm e)
    ((map_mul F.symm e e).symm.trans (congrArg F.symm he))
  exact h.imp (fun h₀ ↦ F.symm.injective (h₀.trans (map_zero F.symm).symm))
    (fun h₁ ↦ F.symm.injective (h₁.trans (map_one F.symm).symm))

end Upq.Aq
end
