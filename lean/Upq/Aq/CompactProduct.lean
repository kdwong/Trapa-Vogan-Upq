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
namespace Upq.Aq.Realized
attribute [local instance] AlgHom.convGroup
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q}
  {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B] (L : Realized d G B)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
local notation "γ" => G.context.conjugation.coordinate
local notation "V" => Fin (p+q) → ℂ

include L in
set_option maxHeartbeats 1050000 in
/-- The centralizer of the diagonal with entries the block indices is connected. -/
theorem connected (e : B) (he : e * e = e) : e = 0 ∨ e = 1 := by
  let := Layout.finite_type G
  let := unitaryCoordinateDefiningRepresentation G.coords
  let w (i : Fin (p+q)) : ℂ := (d.block i).val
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
  let I := TauCeti.HopfIdeal.kerOfSurjective L.restrict L.surj
  have hI (k : (𝒜) →ₐ[ℂ] ℂ) : I.toIdeal ≤ RingHom.ker k.toRingHom ↔
      Commute (atPoint k (unitaryCoordinateDefiningRepresentation G.coords)) (lieAction (V) D) := by
    have hw (i j) : w i = w j ↔ d.block i = d.block j := by simp [w,Fin.ext_iff]
    have hk : I.toIdeal = matrixCentralizerIdeal G.coords.compactCoordinateMatrix (diagonal w) := by
      change RingHom.ker L.restrict.toAlgHom.toRingHom = _
      rw [L.ker,centralizer_diagonal_ideal,Layout.compactIdeal]
      simp only [ne_eq,hw]
    rw [hk,matrixCentralizerIdeal_le_ker_iff _ _ k,
      ← commute_map_iff LinearMap.toMatrixAlgEquiv'.injective,
      unitaryCoordinateDefiningRepresentation_point,hd]
    rfl
  let F := Ideal.quotientKerAlgEquivOfSurjective (f := L.restrict.toAlgHom) L.surj
  have h := finiteSemisimpleCentralizerConnected (𝒜) (V) (CompactProduct.connectedPair G)
    (unitaryCoordinateDefiningRepresentation G.coords) D I hi hs hI (F.symm e)
    ((map_mul F.symm e e).symm.trans (congrArg F.symm he))
  exact h.imp (fun h₀ ↦ F.symm.injective (h₀.trans (map_zero F.symm).symm))
    (fun h₁ ↦ F.symm.injective (h₁.trans (map_one F.symm).symm))

open private stable_kernel from AlgebraicFPP.Symplectic.UnitaryRealRestrictions

theorem compact_ideal_real (a : 𝒜) (ha : L.restrict a = 0) :
    L.restrict ((γ).equiv a) = 0 := by
  refine stable_kernel (γ) L.restrict L.separates ?_ a ha
  intro k
  rw [L.ker]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,j,hij,rfl⟩
  change ((γ).point (L.points k)).ofConv (G.coords.compactCoordinateMatrix i j) = 0
  rw [G.coords.coordinate_star_apply,← map_inv L.points]
  exact (congrArg star (L.matrix_diag k⁻¹ j i (Ne.symm hij))).trans (star_zero ℂ)

def compactReal : CoordinateConjugation B :=
  (γ).quotient L.restrict L.surj L.compact_ideal_real

include L in
/-- The compact Levi is the closed real subgroup defined by the block equations. -/
theorem reductive : IsLinearlyReductive.{0} B := by
  have hA := G.algebraic.separates
  let y := (compactIntegral G.points G.continuous).ofConv
  have hy := (integral_iff hA y).mp (compactIntegral_isLeftIntegral G.points G.continuous G.separate)
  refine reductive_quotient hA L.separates (γ) L.compactReal L.restrict
    (CoordinateConjugation.quotient_apply _ _ _ _) y hy L.surj ?_
  intro x hx
  by_contra hn
  have hc (k : G.K) (a : 𝒜) : (G.points k).ofConv ((γ).equiv a) = conj ((G.points k).ofConv a) := by
    conv_rhs => rw [← G.real k,CoordinateConjugation.point_apply,Complex.conj_conj]
  exact (ne_of_gt (haar_positive (γ) G.points G.continuous G.separate hc x hn))
    (congrArg Complex.re hx)

end Upq.Aq.Realized
end
