import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteRows
import AlgebraicFPP.UnitaryDefiniteTriangular

/-! The ordinary angular identities before the two scalar shifts. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)
open SpectralPolynomial.MatrixUnit
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]
local notation "J" => d.DefiniteAxis
local notation "Mat" => Matrix d.DefiniteAxis d.DefiniteAxis (Module.End ℝ Y)
local notation "c₀" => axisShift p q

/-- Here $E$ denotes the unshifted matrix of generators. The terms
$2\rho$ come from the top exterior twist of coinduction. -/
structure AxisLaws (E : Mat) (v : Y) (t : Y →ₗ[ℝ] ℝ) : Prop where
  normalize : t v = 1
  compact : ∀ a b : J, a.1 = b.1 → a.2.1 = b.2.1 →
    E a b v = if a = b then
      (d.leviContent a.1 + blockRowOrientation a.2.1 (d.block a.1) +
        2*d.rhoRadical a.1) • v else 0
  upper : ∀ a c b : J, a.1 = c.1 → a.2.2.val = c.2.2.val → a.2.1 ≠ c.2.1 →
    a.1 = b.1 → c.2.1 = b.2.1 → a.2.2.val ≤ b.2.2.val → ∀ w,
    t (E a b w) + t (E c b w) =
      if a.2.2.val = b.2.2.val then
        (d.leviContent a.1 + (d.block a.1).padded b.2.2.val +
          (((d.block a.1).topSize + (d.block a.1).bottomSize : ℝ)-1)/2 - b.2.2.val +
          2*d.rhoRadical a.1) * t w
      else 0
  lower : ∀ a b c : J, b.1 = c.1 → b.2.2.val = c.2.2.val → b.2.1 ≠ c.2.1 →
    a.1 = b.1 → b.2.2.val < a.2.2.val → ∀ w, t (E a b w) = t (E a c w)

variable (r : Bool) (k : Fin d.length) (E : Matrix d.DefiniteAxis d.DefiniteAxis (Module.End ℝ Y))


def axisCorrection : ℝ :=
  (((d.axisDecomposition r).above k).card : ℝ) - c₀ - (d.block k).content

def axisCorner : Matrix (↥((d.axisDecomposition r).piece k).axes) (↥((d.axisDecomposition r).piece k).axes) (Module.End ℝ Y) :=
  ((d.axisDecomposition r).piece k).matrix (E + (-c₀) • 1) + (-(d.block k).content) • 1

theorem axisCorner_apply (i j : ↥((d.axisDecomposition r).piece k).axes) (v : Y) :
    d.axisCorner r k E i j v =
      E i.val j.val v + d.axisCorrection r k • (if i = j then v else 0) := by
  rw [axisCorner,Matrix.add_apply,LinearMap.add_apply,Cut.matrix_apply]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Subtype.val_inj,
    LinearMap.add_apply,LinearMap.smul_apply]
  change E i j v + (-c₀) • ((if i = j then (1 : Module.End ℝ Y) else 0) v) +
    (((d.axisDecomposition r).above k).card : ℝ) • (if i = j then v else 0) +
    (-(d.block k).content) • ((if i = j then (1 : Module.End ℝ Y) else 0) v) = _
  split_ifs <;> simp only [Module.End.one_apply,LinearMap.zero_apply,axisCorrection] <;> module

include o in
theorem axisCorrection_compact (s : Bool) :
    d.leviContent k + blockRowOrientation s (d.block k) + 2*d.rhoRadical k +
      d.axisCorrection r k = (d.block k).rowOffset s - blockRowSize s (d.block k) := by
  have h := d.axis_normalization o r k
  unfold axisCorrection UnitaryBlock.rowOffset blockRowImbalance
  cases s <;> simp only [blockRowSize,Bool.not_false,Bool.not_true,if_true,
    Bool.false_eq_true,if_false] <;> linear_combination h

end UnitaryBlockDatum

end ClassicalFPP
