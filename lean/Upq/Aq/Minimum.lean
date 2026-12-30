import Upq.Aq.CompactTangent
import AlgebraicFPP.GradedEvaluationInjective
import Upq.Aq.ScalarCoordinate
import Upq.Aq.CoinducedAction

/-! # The minimum grade in normalized coinduction for the ordered parabolic -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Parabolic
variable (P : Parabolic G J)

theorem grading_tangent : ∃ d, P.N.ambientPair.inclusion d = P.grading.val := by
  obtain ⟨d,hd⟩ := (P.compactDiagonal P.heights).property
  exact ⟨d,(DFunLike.congr_fun P.compactAtLevi_incl d).symm.trans (congrArg Subtype.val hd)⟩

/-- The compact grading whose weights on the opposite nilradical are strictly negative. -/
def negativeGrading : P.N.stage.NegativeGrading where
  complement := P.opposite.toSubmodule
  disjoint := P.isCompl.symm
  index := P.roots
  basis := P.oppositeBasis
  weight := P.rootGrade
  grading := P.into P.grading
  eigen := P.oppositeWeight
  negative := P.rootGrade_neg
  tangent := P.grading_tangent.choose
  compact := P.grading_tangent.choose_spec

variable (Z : Representations.{0} P.pair)

local notation "A" => P.N.normalizedInflationFunctor.obj Z
theorem grade_bound (s : ℂ) (hs : ∀ v, (A).action (P.into P.grading) v = s • v)
    (w : ℂ) (hw : w.re ≤ s.re) (v : (P.N.normalizedCoinductionFunctor.obj Z).V)
    (hv : (P.N.normalizedCoinductionFunctor.obj Z).action P.grading.val v = w • v) (hn : v ≠ 0) :
    w = s ∧ P.ev Z v ≠ 0 := by
  exact coinduced_bound P.N.parabolic (A) P.N.ambient_bracket P.isCompl.symm P.oppositeBasis
    P.rootGrade (P.into P.grading) P.oppositeWeight P.rootGrade_neg s hs w hw v hv hn

end Parabolic

section
/-! ## The lowest possible weight for the coinduction with a middle factor -/

open Finset

theorem Layout.weight_sum (d : Layout J p q) (f : Fin J.length → ℂ) :
    ∑ i, f (d.block i) = ∑ k : Fin J.length, (J[k].size:ℂ) * f k := by
  rw [← sum_fiberwise' univ d.block f]
  simp only [sum_const,d.block_count,nsmul_eq_mul]

namespace Relative
open Rows
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  (C : ProductCoordinates X Z)

def floorWeight (p q m : ℕ) (e : ℤ) : ℂ := 2 * m * ((e:ℂ) + p + q + m)

theorem trace_grading (P : Parabolic H (frame p q m 0 e hn hm)) :
    P.layout.traces (H.coords.lie P.grading.val) +
      P.N.determinant.differential (P.into P.grading) = floorWeight p q m e := by
  rw [P.determinant,Layout.traces]
  change (∑ i, _ * H.coords.lie P.grading.val i i) +
    (∑ i, _ * H.coords.lie P.grading.val i i) = _
  rw [P.grading_eq,← sum_add_distrib]
  simp only [Matrix.diagonal_apply_eq,Parabolic.heights,← add_mul]
  let J := frame p q m 0 e hn hm
  let f (i : Fin J.length) :=
    ((exponent J i : ℂ) + detWeight J i) * (1 - i.val)
  change ∑ i, f (P.layout.block i) = _
  rw [P.layout.weight_sum]
  let g (i : Fin 3) := ((J[i.val]'(show i.val < J.length from i.isLt)).size : ℂ) * f i
  change ∑ i, g i = _
  rw [Fin.sum_univ_three]
  simp [g,J,f,frame,Column.size,exponent,detWeight,floorWeight]
  ring

namespace ProductCoordinates
include C

set_option maxHeartbeats 550000 in
theorem inducing_weight (v : Z.V) :
    (P.N.normalizedInflationFunctor.obj Z).action (P.into P.grading) v =
      floorWeight p q m e • v := by
  obtain ⟨x,rfl⟩ := C.f.surjective v
  have hzero : (H.coords.lie P.grading.val).submatrix C.s.idx C.s.idx = 0 := by
    rw [P.grading_eq]
    ext i j
    simp [Matrix.diagonal_apply,Parabolic.heights,C.s.member_val]
  change P.normalized Z P.grading (C.f x) = _
  rw [P.normalized_apply,C.action,hzero,map_zero,map_zero,LinearMap.zero_apply,map_zero,zero_add,
    ← add_smul,trace_grading]

theorem minimum (w : ℂ) (hw : w.re ≤ (floorWeight p q m e).re) (v : (P.N.normalizedCoinductionFunctor.obj Z).V)
    (hv : (P.N.normalizedCoinductionFunctor.obj Z).action P.grading.val v = w • v) (hn : v ≠ 0) :
    w = floorWeight p q m e ∧ P.ev Z v ≠ 0 :=
  P.grade_bound Z _ C.inducing_weight w hw v hv hn

end ProductCoordinates
end Relative
end

end Upq.Aq

end
