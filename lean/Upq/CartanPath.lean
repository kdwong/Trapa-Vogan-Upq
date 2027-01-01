import Upq.CompactLogarithm
import Upq.CompactGenerators

/-! # Exponentials in the real group and in its maximal compact subgroup -/

noncomputable section
open ClassicalFPP Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Upq.Cartan
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q
local notation "Mat" => UnitaryMatrixLie p q

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℂ _
attribute [local instance 100] LieRing.ofAssociativeRing

private def exponential (X : Mat) : Matˣ :=
  ⟨exp X,exp (-X),by rw [← exp_add_of_commute (Commute.refl X).neg_right,
    add_neg_cancel,exp_zero],by rw [← exp_add_of_commute (Commute.refl X).neg_left,
    neg_add_cancel,exp_zero]⟩

variable (G : UnitaryPair p q) {Z : G.g}

def path (hZ : G.context.conjugation.lie Z = Z) (t : ℝ) : RealGroup p q := by
  let X := G.coords.lie Z
  have he : X = -(J * star X * J) := by
    simpa only [hZ,star_eq_conjTranspose] using G.coords.lieConjugation Z
  have hs : SemiconjBy J (t • X) (-star (t • X)) := by
    have hx : J * X = -(star X) * J := by
      conv_lhs => rw [he]
      rw [mul_neg,← mul_assoc,← mul_assoc,signature_mul,one_mul,neg_mul]
    unfold SemiconjBy
    rw [star_smul,star_trivial,← smul_neg,mul_smul_comm,smul_mul_assoc,hx]
  refine ⟨exponential (t • X),?_⟩
  change star (exp (t • X)) * J * exp (t • X) = J
  rw [star_exp]
  simpa only [neg_neg] using hs.exp_neg_mul_mul_exp_eq_self

theorem continuous_path (hZ : G.context.conjugation.lie Z = Z) :
    Continuous (path G hZ) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun t : ℝ ↦ exp (t • G.coords.lie Z))
    fun_prop
  · change Continuous (fun t : ℝ ↦ exp (-(t • G.coords.lie Z)))
    fun_prop

theorem path_zero (hZ : G.context.conjugation.lie Z = Z) : path G hZ 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change exp ((0:ℝ) • G.coords.lie Z) = 1
  rw [zero_smul,exp_zero]

theorem rotation_path (k : Rotation p q) :
    ∃ D, ∃ h : G.context.conjugation.lie (G.pair.inclusion D) = G.pair.inclusion D,
      path G h 1 = k.val := by
  obtain ⟨X,hj,hx,he⟩ := rotation_log k
  have hc : J * X * J = X := by rw [hj.eq,mul_assoc,signature_mul,mul_one]
  obtain ⟨D,hD⟩ := (G.coords.compactMatrixMap_range X).mpr
    ((CompactFactor.signature_fixed X).mpr hc)
  change G.coords.lie (G.pair.inclusion D) = X at hD
  have h : G.context.conjugation.lie (G.pair.inclusion D) = G.pair.inclusion D := by
    apply G.coords.lie.injective
    change G.coords.lie (G.context.conjugation.lie (G.pair.inclusion D)) = G.coords.lie (G.pair.inclusion D)
    rw [G.coords.lieConjugation,hD,← star_eq_conjTranspose,hx,mul_neg,neg_mul,neg_neg,hc]
  refine ⟨D,h,?_⟩
  apply Subtype.ext
  apply Units.ext
  change exp ((1:ℝ) • G.coords.lie (G.pair.inclusion D)) = matrix k.val
  rw [one_smul,hD,he]

end Upq.Cartan
end
