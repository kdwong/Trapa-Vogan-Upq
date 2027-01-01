import Upq.Aq.ThetaInduction
import Upq.Aq.ThetaWeights

/-! # The inducing character in the two systems of coordinates -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Vogan.Data
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} (D : Data p q)
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]

/-- The matrix conditions only involve the row positions and sizes.
The angular and split characters are supplied separately. -/
abbrev marked (t : Bool) : UnitaryBlockDatum p q where
  length := D.length
  block k := ⟨D.r k,D.s k,if t then D.angular k + D.trace k else 0,
    if t then D.shape k else .rectangle, if t then fun i ↦ D.t k i / 2 else 0⟩
  topBlock := D.top
  bottomBlock := D.bottom

def place (x y : Bool) (Q : G.coords.BlockInductionCoordinates (D.marked x) B H) :
    G.coords.BlockInductionCoordinates (D.marked y) B H where
  order := Q.order
  splitBasis := Q.splitBasis
  orthonormal := Q.orthonormal
  hermitian := Q.hermitian
  support := Q.support
  parabolic := Q.parabolic
  levi := Q.levi
  radical := Q.radical
  borel := Q.borel
  parabolic_entries := Q.parabolic_entries
  levi_entries := Q.levi_entries
  radical_entries := Q.radical_entries
  borel_entries := Q.borel_entries
  levi_le := Q.levi_le
  borel_le := Q.borel_le
  projection := Q.projection
  projection_entries := Q.projection_entries
  restriction := Q.restriction
  restriction_surjective := Q.restriction_surjective
  restriction_kernel := Q.restriction_kernel
  cartanRestriction := Q.cartanRestriction
  cartanRestriction_surjective := Q.cartanRestriction_surjective
  cartanRestriction_kernel := Q.cartanRestriction_kernel
  ambientPair := Q.ambientPair
  parabolicPair := Q.parabolicPair
  leviPair := Q.leviPair
  splitLeviPair := Q.splitLeviPair
  borelPair := Q.borelPair
  ambientPairPresentation := Q.ambientPairPresentation
  parabolicPairPresentation := Q.parabolicPairPresentation
  leviPairPresentation := Q.leviPairPresentation
  splitLeviPairPresentation := Q.splitLeviPairPresentation
  borelPairPresentation := Q.borelPairPresentation
  ambient_restriction := Q.ambient_restriction
  parabolic_inclusion := Q.parabolic_inclusion
  levi_inclusion := Q.levi_inclusion
  split_restriction := Q.split_restriction
  borel_inclusion := Q.borel_inclusion
  radical_finite := Q.radical_finite
  radicalCoaction := Q.radicalCoaction
  radical_adjoint := Q.radical_adjoint
  radicalAction := Q.radicalAction
  radical_bracket := Q.radical_bracket

theorem positive (v : D.Index) : D.differential .positive v =
    D.datum.leviContent v.1 + D.datum.splitExponent v + D.datum.splitRho v := by
  rw [D.levi,D.exponent]
  rfl

variable {D}

theorem Standard.circle (h : D.Standard) (i : D.Index) (z : ℤ) :
    (if i.2.val < min (D.r i.1) (D.s i.1) then (z : ℝ) = 2 * D.datum.leviContent i.1
    else if D.r i.1 ≠ D.s i.1 ∧ i.2.val = min (D.r i.1) (D.s i.1) then
      (z : ℝ) = D.datum.leviContent i.1 else z = 0) ↔ z = D.compact i := by
  rw [D.levi,central,compact]
  split
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Int.cast_inj]
  split
  next he =>
    have hu := h.unpaired _ he.1
    rw [angular,hu,Int.cast_add,add_self_div_two,Int.cast_inj]
    simp
  rfl

theorem Standard.line_iff (h : D.Standard) (Q : G.coords.BlockInductionCoordinates D.layout B H)
    (W : Representations.{0} Q.borelPair) :
    D.line .positive Q W ↔ (show G.coords.BlockInductionCoordinates D.datum B H from
      D.place false true Q).HasInducingCharacter W := by
  unfold line UnitaryMatrixCoordinates.BlockInductionCoordinates.HasInducingCharacter
  simp only [D.positive]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · exact fun hv ↦ ⟨fun i ↦ D.compact (Q.order i),fun i ↦ (h.circle _ _).mpr rfl,hv⟩
  rintro ⟨a,ha,hk⟩
  have he : a = fun i ↦ D.compact (Q.order i) := funext fun i ↦ (h.circle _ _).mp (ha i)
  subst a
  exact hk

end Upq.Aq.Vogan.Data
end
