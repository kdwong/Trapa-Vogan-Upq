import AlgebraicFPP.UnitaryDefiniteUnits

/-! Support and signature of a lowering unit in the original basis. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-- The row and column of a definite matrix unit have the indicated
signatures also in the original orthonormal basis. -/
theorem definiteUnit_signatures {s t : ℂ} (hs : s*s = 1) (ht : t*t = 1) (i j : Fin r) :
    let X := C.lie (Q.definiteUnit k s t i j).val
    unitarySignatureMatrix p q * X = s • X ∧ X * unitarySignatureMatrix p q = t • X := by
  let e := conjugateBasis Q.splitBasis
  have hm (X Y : M) : e (X * Y) = e X * e Y :=
    (ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul Q.splitBasis X Y).symm
  have hG : e (unitarySignatureMatrix p q) = d.splitGram Q.order := by
    change (Q.splitBasis : M)⁻¹ * unitarySignatureMatrix p q * (Q.splitBasis : M) = _
    rw [Matrix.inv_eq_left_inv Q.orthonormal,Q.hermitian]
  let X := C.lie (Q.definiteUnit k s t i j).val
  have hu : e X = (a₀).unit s t i j := Q.split_definiteUnit k s t i j
  change unitarySignatureMatrix p q * X = s • X ∧ X * unitarySignatureMatrix p q = t • X
  constructor
  · apply e.injective
    change e (unitarySignatureMatrix p q * X) = e (s • X)
    rw [hm,hG,map_smul,hu]
    exact (gram_unit d Q.order k hs ht i j).1
  apply e.injective
  change e (X * unitarySignatureMatrix p q) = e (t • X)
  rw [hm,hG,map_smul,hu]
  exact (gram_unit d Q.order k hs ht i j).2

/-- Nonzero entries of a lowering unit occur in block $k$, from
the definite subspace of sign $s$ to the one of sign $-s$. -/
theorem lowering_entries {s : ℂ} (hs : s*s = 1) (i j : Fin r) (u v : I)
    (h : C.lie (Q.definiteUnit k (-s) s i j).val u v ≠ 0) :
    d.coordinateBlock u = k ∧ d.coordinateBlock v = k ∧
    (if UnitarySection.row p q u then (-1 : ℂ) else 1) = -s ∧
    (if UnitarySection.row p q v then (-1 : ℂ) else 1) = s := by
  let x := (Q.definiteUnit k (-s) s i j).val
  have h₀ := (Q.split_support (fun a b ↦ a ≠ k ∨ b ≠ k) x).mpr (by
    intro u v h'
    unfold x
    rw [Q.split_definiteUnit]
    exact unit_off d Q.order k _ _ _ _ _ _ h')
  obtain ⟨hl,hr⟩ := Q.definiteUnit_signatures k (s := -s) (by rw [neg_mul_neg,hs]) hs i j
  have h₁ := congrArg (fun A : M ↦ A u v) hl
  have h₂ := congrArg (fun A : M ↦ A u v) hr
  rw [signature_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul] at h₁
  rw [signature_diagonal,mul_diagonal,Matrix.smul_apply,smul_eq_mul,mul_comm] at h₂
  exact ⟨Classical.byContradiction fun e ↦ h (h₀ u v (.inl e)),Classical.byContradiction fun e ↦ h (h₀ u v (.inr e)),
    mul_right_cancel₀ h h₁,mul_right_cancel₀ h h₂⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
