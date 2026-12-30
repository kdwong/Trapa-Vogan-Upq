import ClassicalFPP.SectionSixInducingCompactExponents
import ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-! The full normalized Lie character of the actual unitary Borel,
with the original assigned split parameters. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFour
universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "M" => UnitaryMatrixLie p q

def unitarySplitBorelMatrix : Q.borel →ₗ⁅ℂ⁆ M where
  toFun X := (Q.splitBasis⁻¹ : M) * C.lie (X : g) * (Q.splitBasis : M)
  map_add' X Y := by
    change (Q.splitBasis⁻¹ : M) * C.lie ((X : g) + (Y : g)) * (Q.splitBasis : M) = _
    simp only [map_add, mul_add, add_mul]
  map_smul' c X := by
    change (Q.splitBasis⁻¹ : M) * C.lie (c • (X : g)) * (Q.splitBasis : M) = _
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  map_lie' {X Y} := by
    have hS : (Q.splitBasis : M) * (Q.splitBasis⁻¹ : M) = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
    have hprod (U V : M) :
        ((Q.splitBasis⁻¹ : M) * U * (Q.splitBasis : M)) *
          ((Q.splitBasis⁻¹ : M) * V * (Q.splitBasis : M)) =
        (Q.splitBasis⁻¹ : M) * (U * V) * (Q.splitBasis : M) := by
      calc
        _ = (Q.splitBasis⁻¹ : M) * U *
          ((Q.splitBasis : M) * (Q.splitBasis⁻¹ : M)) * V * (Q.splitBasis : M) := by simp only [mul_assoc]
        _ = _ := by rw [hS, mul_one]; simp only [mul_assoc]
    change (Q.splitBasis⁻¹ : M) * C.lie (⁅(X : g), (Y : g)⁆) * (Q.splitBasis : M) = _
    rw [C.lie.map_lie]
    simp only [Ring.lie_def, hprod, mul_sub, sub_mul]

private theorem unitarySplitBasis_inverse_star :
    (Q.splitBasis⁻¹ : M) = star (Q.splitBasis : M) := by
  have h := congrArg (fun T : M ↦ T * (Q.splitBasis⁻¹ : M)) Q.orthonormal
  have hS : (Q.splitBasis : M) * (Q.splitBasis⁻¹ : M) = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  simp only [mul_assoc, hS, mul_one, one_mul] at h
  exact h.symm

theorem unitarySplitLeviMatrix_offBlock (X : g) (hX : X ∈ Q.levi)
    (i j : Fin (p + q)) (hij : (Q.order i).1 ≠ (Q.order j).1) :
    ((Q.splitBasis⁻¹ : M) * C.lie X * (Q.splitBasis : M)) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d.coordinateBlock k = (Q.order i).1
  · by_cases hl : d.coordinateBlock l = (Q.order j).1
    · have hkl : d.coordinateBlock k ≠ d.coordinateBlock l := by
        intro h
        exact hij (hk.symm.trans (h.trans hl))
      rw [(Q.levi_entries X).mp hX k l hkl, mul_zero, zero_mul]
    · rw [Q.support l j hl, mul_zero]
  · rw [unitarySplitBasis_inverse_star]
    change star ((Q.splitBasis : M) k i) * C.lie X k l * (Q.splitBasis : M) l j = 0
    rw [Q.support k i hk, star_zero, zero_mul, zero_mul]

/-- Every diagonal entry of a bracket in the actual normalized Borel
vanishes in its prescribed split coordinates. -/
theorem unitarySplitBorelMatrix_bracket_diagonal (X Y : Q.borel) (i : Fin (p + q)) :
    ⁅unitarySplitBorelMatrix Q X, unitarySplitBorelMatrix Q Y⁆ i i = 0 := by
  change (∑ j, unitarySplitBorelMatrix Q X i j * unitarySplitBorelMatrix Q Y j i) -
    (∑ j, unitarySplitBorelMatrix Q Y i j * unitarySplitBorelMatrix Q X j i) = 0
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases heq : i = j
  · subst j
    ring
  by_cases hb : (Q.order i).1 = (Q.order j).1
  · have hval : (Q.order i).2.val ≠ (Q.order j).2.val := by
      intro h
      apply heq
      apply Q.order.injective
      exact Sigma.ext hb ((Fin.heq_ext_iff
        (congrArg (fun k ↦ (d.block k).topSize + (d.block k).bottomSize) hb)).mpr h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hX := ((Q.borel_entries (X : g)).mp X.property).2 j i hlt
      have hY := ((Q.borel_entries (Y : g)).mp Y.property).2 j i hlt
      change unitarySplitBorelMatrix Q X j i = 0 at hX
      change unitarySplitBorelMatrix Q Y j i = 0 at hY
      rw [hX, hY, mul_zero, mul_zero, sub_self]
    · have hX := ((Q.borel_entries (X : g)).mp X.property).2 i j hgt
      have hY := ((Q.borel_entries (Y : g)).mp Y.property).2 i j hgt
      change unitarySplitBorelMatrix Q X i j = 0 at hX
      change unitarySplitBorelMatrix Q Y i j = 0 at hY
      rw [hX, hY, zero_mul, zero_mul, sub_self]
  · have hX := unitarySplitLeviMatrix_offBlock Q (X : g)
      (((Q.borel_entries (X : g)).mp X.property).1) i j hb
    have hY := unitarySplitLeviMatrix_offBlock Q (Y : g)
      (((Q.borel_entries (Y : g)).mp Y.property).1) i j hb
    change unitarySplitBorelMatrix Q X i j = 0 at hX
    change unitarySplitBorelMatrix Q Y i j = 0 at hY
    rw [hX, hY, zero_mul, zero_mul, sub_self]

/-- The normalized inducing differential is a Lie character for every
assigned split parameter, including zero parameters. -/
def unitaryNormalizedBorelDifferential : Q.borel →ₗ⁅ℂ⁆ ℂ where
  toFun X := unitaryInducingDifferential Q.order (unitarySplitBorelMatrix Q X)
  map_add' X Y := by
    simp only [unitaryInducingDifferential, map_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [unitaryInducingDifferential, map_smul, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_lie' {X Y} := by
    simp only [unitaryInducingDifferential, LieHom.map_lie, unitarySplitBorelMatrix_bracket_diagonal,
      mul_zero, zero_mul, Finset.sum_const_zero, Ring.lie_def, mul_comm, sub_self]

theorem unitaryNormalizedBorelDifferential_apply (X : Q.borel) :
    unitaryNormalizedBorelDifferential Q X =
      ∑ i, ((d.leviContent (Q.order i).1 + d.splitExponent (Q.order i) +
        d.splitRho (Q.order i) : ℝ) : ℂ) *
          ((Q.splitBasis⁻¹ : M) * C.lie (X : g) * (Q.splitBasis : M)) i i := rfl

end ClassicalFPP.SectionSix
