import AlgebraicFPP.Symplectic.BlockOrderedBasis
import AlgebraicFPP.Symplectic.CompactBlockEntries

/-! The ordered matrix entries of the nilradical and the associated matrix units. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (r : d.LowerOrder)
local notation "M" => UnitaryMatrixLie p q
local notation "I" => Fin (p + q)
local notation "b" => fun i ↦ (r.slot i).1
local notation "σ" => r.slot.trans Q.order.symm


local notation "S" => ↥(slots (b))

def radicalEntries : Q.radical →ₗ[ℂ] ((S) → ℂ) where
  toFun X := fun a ↦ Q.orderedLie r X.val a.val.1 a.val.2
  map_add' X Y := by
    change (fun a : S ↦ Q.orderedLie r (X.val + Y.val) a.val.1 a.val.2) = _
    rw [map_add]; rfl
  map_smul' c X := by
    change (fun a : S ↦ Q.orderedLie r (c • X.val) a.val.1 a.val.2) = _
    rw [map_smul]; rfl

theorem radicalEntries_bijective : Function.Bijective (Q.radicalEntries r) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    apply (Q.orderedLie r).injective
    ext i j
    by_cases hij : (b) j < (b) i
    · exact congrFun h ⟨(i,j),(mem_slots (b) i j).mpr hij⟩
    change Q.orderedLie r (X : g) i j = Q.orderedLie r (Y : g) i j
    rw [(Q.ordered_radical r _).mp X.property i j hij,
      (Q.ordered_radical r _).mp Y.property i j hij]
  intro f
  let x := (Q.orderedLie r).symm (strictMatrix (b) f)
  have hx : Q.orderedLie r x = strictMatrix (b) f := (Q.orderedLie r).apply_symm_apply _
  have hm : x ∈ Q.radical := (Q.ordered_radical r x).mpr (by
    rw [hx]; exact strictMatrix_zero (b) f)
  refine ⟨⟨x,hm⟩,?_⟩
  funext a
  change Q.orderedLie r x a.val.1 a.val.2 = f a
  rw [hx,strictMatrix_apply]

def radicalEquiv : Q.radical ≃ₗ[ℂ] ((S) → ℂ) :=
  LinearEquiv.ofBijective _ (Q.radicalEntries_bijective r)

theorem radical_matrix_unit (a : S) :
    Q.orderedLie r ((Q.radicalEquiv r).symm (Pi.basisFun ℂ (S) a)).val =
      Matrix.single a.val.1 a.val.2 1 := by
  let Y := (Q.radicalEquiv r).symm (Pi.basisFun ℂ (S) a)
  have h : Q.radicalEquiv r Y = Pi.basisFun ℂ (S) a := (Q.radicalEquiv r).apply_symm_apply _
  ext i j
  rw [Matrix.single_apply]
  by_cases he : a.val.1 = i ∧ a.val.2 = j
  · rw [if_pos he]
    obtain ⟨hi,hj⟩ := he
    subst i j
    exact (congrFun h a).trans (by rw [Pi.basisFun_apply,Pi.single_eq_same])
  rw [if_neg he]
  by_cases hij : (b) j < (b) i
  · let c : S := ⟨(i,j),(mem_slots (b) i j).mpr hij⟩
    have hc : c ≠ a := fun hc ↦ he ⟨congrArg (fun t : S ↦ t.val.1) hc.symm,
      congrArg (fun t : S ↦ t.val.2) hc.symm⟩
    exact (congrFun h c).trans (by rw [Pi.basisFun_apply,Pi.single_eq_of_ne hc])
  exact (Q.ordered_radical r _).mp Y.property i j hij

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
