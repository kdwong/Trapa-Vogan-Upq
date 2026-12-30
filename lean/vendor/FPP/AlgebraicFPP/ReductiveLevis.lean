import AlgebraicFPP.CompactRealization
import AlgebraicFPP.WeaklyGood
import ClassicalFPP.SectionTenQuotientReductive
import ClassicalFPP.SectionTenHaarPositive
import ClassicalFPP.ParabolicCoordinateConjugation
import ClassicalFPP.ComplexPointFamily

/-! Reductivity of the compact Levis occurring in a weakly good realization. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv MeasureTheory
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule CompactHecke SectionTen

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)
local notation "C" => ℂ ⊗[ℝ] A
local notation "γ" => CoordinateConjugation.complexification A
local notation "ε" => K.complexPoints

theorem evaluation_conjugate (k : K.K) (a : C) :
    ((ε) k).ofConv ((γ).equiv a) = conj (((ε) k).ofConv a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul z a =>
    change complexPoint A (K.point k).ofConv ((γ).equiv (z ⊗ₜ[ℝ] a)) =
      conj (complexPoint A (K.point k).ofConv (z ⊗ₜ[ℝ] a))
    rw [CoordinateConjugation.complexification_tmul,complexPoint_tmul,complexPoint_tmul,
      map_mul,Complex.conj_ofReal]

include K in
/-- A real closed algebraic subgroup of the complexification of a compact
group is linearly reductive, provided its coordinate ring is separated
by complex points. -/
theorem subgroup_reductive {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (hB : AlgebraicPointsSeparate B) (δ : CoordinateConjugation B)
    (r : (C) →ₐc[ℂ] B) (hs : Function.Surjective r)
    (hr : ∀ x, δ.equiv (r x) = r ((γ).equiv x)) :
    IsLinearlyReductive.{0} B := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let y := (compactIntegral (ε) K.regular).ofConv
  have hy := (integral_iff K.algebraicPoints y).mp
    (compactIntegral_isLeftIntegral (ε) K.regular K.separating)
  refine reductive_quotient K.algebraicPoints hB (γ) δ r hr y hy hs ?_
  intro x hx
  by_contra hn
  have hp := haar_positive (γ) (ε) K.regular K.separating K.evaluation_conjugate x hn
  exact (ne_of_gt hp) (congrArg Complex.re hx)

variable [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}

include K in
/-- The grading is purely imaginary. Its stabilizer is therefore
defined over the reals, and the preceding proposition applies to the
compact Levi of every proper θ-stable parabolic. -/
theorem reductiveLevis (hP : P.AdjointDefinedOverReal) : ReductiveLevis P := by
  intro B hB hHopf Q
  letI := finiteType_levi Q
  have hp : AlgebraicPointsSeparate B :=
    fun _ _ he ↦ (affine B).separates fun p ↦ he p.ofConv
  exact K.subgroup_reductive hp (Q.compactLeviCoordinateConjugation hP)
    Q.restriction Q.restriction_surjective (Q.compactLeviCoordinateConjugation_apply hP)

end ClassicalFPP.ABPTV.CompactRealization
