import Upq.Aq.FactorOperators

/-! # The inclusion of each summand of the Levi Lie algebra -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Blocks.Factors
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  (F : Factors P) (i : Fin I.length)
local notation "ι" => Fin (F.r i + F.s i)

abbrev unit (a b : ι) := P.unitAt (((F.u i).member a).trans ((F.u i).member b).symm)

def insertBlock : (F.K i).g →ₗ[ℂ] P.levi where
  toFun x := ∑ a, ∑ b, (F.K i).coords.lie x a b • F.unit i a b
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]

theorem insert_unit (a b : ι) :
    F.insertBlock i ((F.K i).coords.generatorUnit a b) = F.unit i a b := by
  simp [insertBlock,UnitaryMatrixCoordinates.lie_generatorUnit,Matrix.single_apply,
    ite_smul,ite_and]

private theorem unit_lie (a b c d : ι) :
    ⁅F.unit i a b,F.unit i c d⁆ =
      (if b = c then F.unit i a d else 0) - if a = d then F.unit i c b else 0 := by
  have h := G.coords.generator_bracket
    ((F.u i).idx a) ((F.u i).idx b) ((F.u i).idx c) ((F.u i).idx d)
  simp only [(F.u i).idx.injective.eq_iff] at h
  split_ifs at h ⊢ <;> exact Subtype.ext h

def lieInclusion : (F.K i).g →ₗ⁅ℂ⁆ P.levi where
  toLinearMap := F.insertBlock i
  map_lie' {x y} := by
    change F.insertBlock i ⁅x,y⁆ = ⁅F.insertBlock i x,F.insertBlock i y⁆
    rw [(F.K i).coords.generator_expansion x,(F.K i).coords.generator_expansion y]
    simp only [sum_lie,lie_sum,smul_lie,lie_smul,map_sum,map_smul,
      UnitaryMatrixCoordinates.generator_bracket,insert_unit,map_sub,apply_ite (F.insertBlock i),map_zero,unit_lie]

def action (Z : Representations.{0} P.pair) :
    UnitaryMatrixLie (F.r i) (F.s i) →ₗ⁅ℂ⁆ Module.End ℂ Z.V :=
  Z.action.comp ((F.lieInclusion i).comp (F.K i).coords.lie.symm.toLieHom)

theorem action_unit (Z : Representations.{0} P.pair) (a b : ι) :
    F.action i Z (Matrix.single a b 1) = F.large Z i (a,b) :=
  congrArg Z.action (F.insert_unit i a b)

end Upq.Aq.Blocks.Factors
end
