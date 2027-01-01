import Upq.Aq.GradingConnected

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

include L in
theorem connected (e : B) (he : e * e = e) : e = 0 ∨ e = 1 :=
  grading_connected (G := G) d.block L.restrict L.surj L.ker e he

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
