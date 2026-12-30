import ClassicalFPP.SectionSixNormalizedBorelCharacter
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.GroupLikePointCharacter

/-! The full rational compact character of the normalized unitary
inducing coefficient. -/

noncomputable section
open Matrix Module WithConv ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "M" => UnitaryMatrixLie p q

def unitaryBorelCompactPointMap :
    WithConv (D →ₐ[ℂ] ℂ) →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) where
  toFun k := toConv (k.ofConv.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    change Coalgebra.counit (R := ℂ) ((Q.cartanRestriction.comp Q.restriction) a) =
      Coalgebra.counit (R := ℂ) a
    exact CoalgHomClass.counit_comp_apply _ _
  map_mul' k l := by
    apply WithConv.ofConv_injective
    exact AlgHom.convMul_comp_bialgHom_distrib k l (Q.cartanRestriction.comp Q.restriction)

private theorem unitaryCompactBlockMatrix_mul
    (A A' : Matrix (Fin p) (Fin p) ℂ) (B B' : Matrix (Fin q) (Fin q) ℂ) :
    unitaryBlockDiagonal A B * unitaryBlockDiagonal A' B' =
      unitaryBlockDiagonal (A * A') (B * B') := by
  unfold unitaryBlockDiagonal
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

def unitaryBorelCompactPointMatrix : WithConv (D →ₐ[ℂ] ℂ) →* M where
  toFun k := (Q.splitBasis⁻¹ : M) * unitaryBlockDiagonal
    ((C.compact.points (unitaryBorelCompactPointMap Q k)).1 : Matrix (Fin p) (Fin p) ℂ)
    ((C.compact.points (unitaryBorelCompactPointMap Q k)).2 : Matrix (Fin q) (Fin q) ℂ) *
      (Q.splitBasis : M)
  map_one' := by
    simp only [map_one, Prod.fst_one, Prod.snd_one, Units.val_one]
    have hblock : unitaryBlockDiagonal (1 : Matrix (Fin p) (Fin p) ℂ)
        (1 : Matrix (Fin q) (Fin q) ℂ) = (1 : M) := by
      simp [unitaryBlockDiagonal]
    rw [hblock, mul_one]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  map_mul' k l := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul]
    rw [← unitaryCompactBlockMatrix_mul]
    have hS : (Q.splitBasis : M) * (Q.splitBasis⁻¹ : M) = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
    generalize unitaryBlockDiagonal
      ((C.compact.points (unitaryBorelCompactPointMap Q k)).1 : Matrix (Fin p) (Fin p) ℂ)
      ((C.compact.points (unitaryBorelCompactPointMap Q k)).2 : Matrix (Fin q) (Fin q) ℂ) = U
    generalize unitaryBlockDiagonal
      ((C.compact.points (unitaryBorelCompactPointMap Q l)).1 : Matrix (Fin p) (Fin p) ℂ)
      ((C.compact.points (unitaryBorelCompactPointMap Q l)).2 : Matrix (Fin q) (Fin q) ℂ) = V
    calc
      _ = (Q.splitBasis⁻¹ : M) * U *
        ((Q.splitBasis : M) * (Q.splitBasis⁻¹ : M)) * V * (Q.splitBasis : M) := by
          rw [hS, mul_one]
          simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

theorem unitaryBorelCompactPointMatrix_diagonal (k : WithConv (D →ₐ[ℂ] ℂ)) :
    unitaryBorelCompactPointMatrix Q k = Matrix.diagonal (unitaryInducingCartanCoordinate Q k.ofConv) := by
  have h := unitaryInducingCartanMatrix_diagonal C Q k.ofConv
  rw [unitarySplitCompactMatrix_eval, unitaryCompactCoordinateMatrix_eval] at h
  exact h

/-- Each actual compact split diagonal coordinate is a rational
group-like element of the original inducing compact coordinate algebra. -/
def unitaryInducingCartanGroupLike (hD : AlgebraicPointsSeparate D) (i : Fin (p + q)) :
    GroupLike ℂ D := by
  refine ⟨(Q.cartanRestriction.comp Q.restriction) (C.splitCompactMatrix Q.splitBasis i i),
    groupLike_of_point_character hD _ ?_ ?_⟩
  · have h := congrArg (fun T : M ↦ T i i) (map_one (unitaryBorelCompactPointMatrix Q))
    rw [unitaryBorelCompactPointMatrix_diagonal] at h
    simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, unitaryInducingCartanCoordinate] using h
  · intro k l
    have h := congrArg (fun T : M ↦ T i i) (map_mul (unitaryBorelCompactPointMatrix Q) k l)
    simp only [unitaryBorelCompactPointMatrix_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply_eq] at h
    exact h

/-- The complete rational compact inducing character, with every
prescribed integer exponent retained. -/
def unitaryBorelCompactCharacter (hD : AlgebraicPointsSeparate D) (a : Fin (p + q) → ℤ) :
    GroupLike ℂ D := ∏ i, unitaryInducingCartanGroupLike Q hD i ^ a i

theorem unitaryBorelCompactCharacter_point (hD : AlgebraicPointsSeparate D)
    (a : Fin (p + q) → ℤ) (k : D →ₐ[ℂ] ℂ) :
    k (unitaryBorelCompactCharacter Q hD a : D) =
      ∏ i, unitaryInducingCartanCoordinate Q k i ^ a i := by
  let ε : GroupLike ℂ D →* ℂˣ := (Units.map k.toMonoidHom).comp (GroupLike.toUnits ℂ)
  change (ε (∏ i, unitaryInducingCartanGroupLike Q hD i ^ a i) : ℂ) = _
  simp only [map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  rfl

end ClassicalFPP.SectionSix
