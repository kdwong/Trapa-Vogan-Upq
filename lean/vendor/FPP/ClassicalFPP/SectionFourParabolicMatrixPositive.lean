import ClassicalFPP.SectionFourParabolicPositiveFactorProjection
import ClassicalFPP.SectionFourMatrixBorel

/-! Matrix support of the actual positive Levi projection. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- Strictly positive matrices for a specified real diagonal height. -/
def matrixHeightPositiveLie (n : ℕ) (v : Fin n → ℝ) :
    LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j, ¬ v j < v i → A i j = 0}
  zero_mem' := by
    change ∀ i j : Fin n, ¬ v j < v i → (0 : Matrix (Fin n) (Fin n) ℂ) i j = 0
    intros
    rfl
  add_mem' := by
    intro A B hA hB i j hij
    change A i j + B i j = 0
    rw [hA i j hij, hB i j hij, zero_add]
  smul_mem' := by intro z A hA i j hij; change z * A i j = 0; rw [hA i j hij, mul_zero]
  lie_mem' := by
    intro A B hA hB i j hij
    have hm (X Y : Matrix (Fin n) (Fin n) ℂ)
        (hX : ∀ i j, ¬ v j < v i → X i j = 0)
        (hY : ∀ i j, ¬ v j < v i → Y i j = 0) : (X * Y) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : v k < v i
      · rw [hY k j (not_lt_of_ge (hk.le.trans (le_of_not_gt hij))), mul_zero]
      · rw [hX i k hk, zero_mul]
    change (A * B) i j - (B * A) i j = 0
    rw [hm A B hA hB, hm B A hB hA, sub_self]

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "G" => ℂ ⊗[ℝ] g₀
local notation "h" => Q.C.h
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

private theorem positive_weight_re' {c : LieSubalgebra ℂ G} [c.IsCartanSubalgebra]
    (Y : c) {χ : Module.Dual ℂ c} {x : G}
    (hx : x ≠ 0) (hxr : x ∈ rootSpace c χ)
    (hxp : x ∈ positiveRootSubalgebra c Y) : 0 < (χ Y).re := by
  by_contra hn
  let F : Module.Dual ℂ c → LieSubmodule ℂ c G := fun α ↦ rootSpace c α
  let S : Set (Module.Dual ℂ c) := {α | 0 < (α Y).re}
  have hi : iSupIndep F :=
    (iSupIndep_genWeightSpace (M := G) (L := c) (R := ℂ)).comp
      (fun α β he ↦ DFunLike.coe_injective he)
  have hd : Disjoint (F χ).toSubmodule (⨆ α ∈ S, F α).toSubmodule :=
    LieSubmodule.disjoint_toSubmodule.mpr
      (hi.disjoint_biSup (x := χ) (y := S) (show χ ∉ S from hn))
  exact hx (Submodule.disjoint_def.mp hd x hxr hxp)

/-- A Lie map sending the grading element of a Cartan to a real diagonal
sends the corresponding positive root subalgebra into positive matrix support. -/
theorem positiveRoot_projection_matrixHeight
    {c : LieSubalgebra ℂ G} [c.IsCartanSubalgebra] (hc : c ≤ Q.l) (Y : c)
    (n : ℕ) (v : Fin n → ℝ)
    (f : Q.l →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
    (hH : f (LieSubalgebra.inclusion hc Y) = Matrix.diagonal (fun i ↦ (v i : ℂ)))
    (x : (positiveRootSubalgebra c Y).comap Q.l.incl) :
    f x.val ∈ matrixHeightPositiveLie n v := by
  let i := LieSubalgebra.inclusion hc
  letI : LieRingModule c Q.l := LieRingModule.compLieHom Q.l i
  letI : LieModule ℂ c Q.l := LieModule.compLieHom Q.l i
  let I : Q.l →ₗ⁅ℂ,c⁆ G :=
    { toLinearMap := Q.l.incl.toLinearMap
      map_lie' := fun {_ _} ↦ rfl }
  let S : LieSubmodule ℂ c Q.l :=
    (⨆ χ : Module.Dual ℂ c, ⨆ (_ : 0 < (χ Y).re), rootSpace c χ).comap I
  let R := (matrixHeightPositiveLie n v).toSubmodule.comap f.toLinearMap
  have hle : S.toSubmodule ≤ R := by
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := S)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ y hy ↦ ?_
    by_cases hy0 : y = 0
    · rw [hy0]
      exact R.zero_mem
    have hyr : I y ∈ rootSpace c χ :=
      (map_genWeightSpace_le I) (LieSubmodule.mem_map_of_mem hy.2)
    have hp := positive_weight_re' Y (χ := χ.toLinear)
      (fun he ↦ hy0 (Subtype.ext he)) hyr hy.1
    change 0 < (χ Y).re at hp
    have hw : ⁅i Y, y⁆ = χ Y • y :=
      Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hyr Y)
    have hf := congrArg f hw
    rw [LieHom.map_lie, map_smul, show f (i Y) = _ from hH] at hf
    intro i k hik
    change f y i k = 0
    by_contra hzero
    have he : (v i : ℂ) - (v k : ℂ) = χ Y := by
      apply mul_right_cancel₀ hzero
      have hh := congrFun (congrFun hf i) k
      simpa only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, sub_mul,
        mul_comm (f y i k)] using hh
    have hr := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.ofReal_re] at hr
    exact hik (by linarith)
  exact hle (show x.val ∈ S from x.property)

/-- The native positive Levi projects into the corresponding positive
matrix support on each real diagonal factor. -/
theorem leviPositive_projection_matrixHeight (n : ℕ) (v : Fin n → ℝ)
    (f : Q.l →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
    (hH : f ((j) Q.C.positiveElement) = Matrix.diagonal (fun i ↦ (v i : ℂ)))
    (x : Q.leviPositiveRootSubalgebra) : f x.val ∈ matrixHeightPositiveLie n v :=
  positiveRoot_projection_matrixHeight Q Q.cartan_le_levi Q.C.positiveElement n v f hH x

end ClassicalFPP.SectionFour
