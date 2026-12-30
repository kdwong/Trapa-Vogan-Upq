import Upq.AuxiliaryFactors
import Upq.ProductInequalities

/-! # Identification with the ordinary compact polynomial -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
open Interlacing
variable {n : ℕ} {L : Space n} (A : Order n) (hl : L.Rational) (c : ℤ)

def side : Side (A.coeff L) := ⟨A.botFactor hl c,A.weightCasimir hl c⟩

theorem side_hi : (A.side hl c).hi = A.topFactor hl c := by
  rw [A.factor_difference hl c,← add_assoc]
  rfl

theorem side_blocks : A.RadialBlocks (A.coord L) (A.side hl c).hi (A.side hl c).lo
    ((A.side hl c).cas + 1) A.ν (A.offset c) := by
  rw [side_hi]
  exact A.auxiliary_blocks hl c

theorem ordinary_factors (r : ℝ) : A.weightPolynomial hl (1+(c:ℝ)/2-r) =
    (-(A.botFactor hl c) - (r:ℂ) • 1) * (A.topFactor hl c - (r:ℂ) • 1) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    Module.End.one_apply,Submodule.coe_sub,Submodule.coe_neg,bot_val,Submodule.coe_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_sub,top_val,
    Submodule.coe_smul]
  change A.U L _ (A.T L _ x.val) = _
  simp only [U,T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul]
  push_cast
  module

theorem side_poly (r : ℝ) :
    (A.side hl c).poly r = A.weightPolynomial hl (1+(c:ℝ)/2-r) := by
  rw [Side.poly,A.ordinary_factors hl c r,A.side_hi]
  unfold side
  dsimp only
  apply LinearMap.ext
  intro x
  simp only [factor_difference,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.neg_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_add,map_smul]
  push_cast
  module

end Upq.Angular.Order
