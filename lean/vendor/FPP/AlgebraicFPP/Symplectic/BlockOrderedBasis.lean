import AlgebraicFPP.Symplectic.BlockBasisChange
import AlgebraicFPP.Symplectic.OrderedSlots
import Mathlib.Algebra.Lie.Matrix

/-! Compatibility of the block projection and the Borel in the actual
split coordinates, including the triangular conditions within each block. -/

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

def orderedLie : g ≃ₗ⁅ℂ⁆ M :=
  Q.splitCoordinates.trans (Matrix.reindexLieEquiv (σ).symm)

theorem ordered_apply (x : g) (i j : I) :
    Q.orderedLie r x i j = Q.splitCoordinates x ((σ) i) ((σ) j) := rfl

theorem ordered_support (R : Fin d.length → Fin d.length → Prop) (x : g) :
    (∀ i j, R (d.coordinateBlock i) (d.coordinateBlock j) → C.lie x i j = 0) ↔
      ∀ i j, R ((b) i) ((b) j) → Q.orderedLie r x i j = 0 := by
  rw [Q.split_support]
  constructor
  · intro h i j hij
    rw [ordered_apply]
    apply h
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hij
  intro h i j hij
  obtain ⟨k,rfl⟩ := (σ).surjective i
  obtain ⟨l,rfl⟩ := (σ).surjective j
  change Q.orderedLie r x k l = 0
  apply h k l
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hij

theorem ordered_radical (x : g) :
    x ∈ Q.radical ↔ ∀ i j, ¬ (b) j < (b) i → Q.orderedLie r x i j = 0 :=
  (Q.radical_entries x).trans (Q.ordered_support r (fun i j ↦ ¬ j < i) x)

theorem ordered_projection (x : Q.parabolic) (i j : I) :
    Q.orderedLie r (Q.projection x : g) i j =
      if (b) i = (b) j then Q.orderedLie r x.val i j else 0 := by
  split
  next he =>
    have h₀ : ∀ i j, (b) i = (b) j →
        Q.orderedLie r ((Q.projection x : g) - x.val) i j = 0 := by
      apply (Q.ordered_support r Eq _).mp
      intro i j h
      rw [map_sub,Matrix.sub_apply,Q.projection_entries,if_pos h,sub_self]
    simpa only [map_sub,Matrix.sub_apply,sub_eq_zero] using h₀ i j he
  next he =>
    exact (Q.ordered_support r (· ≠ ·) _).mp
      ((Q.levi_entries _).mp (Q.projection x).property) i j he

theorem lower_mem (x : g) (hx : ∀ i j, i < j → Q.orderedLie r x i j = 0) :
    x ∈ Q.parabolic ∧ ∀ X : Q.parabolic, X.val = x → (Q.projection X : g) ∈ Q.borel := by
  constructor
  · exact (Q.parabolic_entries x).mpr ((Q.ordered_support r (· < ·) x).mpr
      (fun i j h ↦ hx i j (r.mono i j h)))
  intro X hX
  refine (Q.borel_entries _).mpr ⟨(Q.projection X).property,?_⟩
  intro i j
  obtain ⟨k,rfl⟩ := (σ).surjective i
  obtain ⟨l,rfl⟩ := (σ).surjective j
  intro h
  let pos (a : d.SplitSlot) := a.2.val
  have ee (u : I) : pos (Q.order ((σ) u)) = pos (r.slot u) :=
    congrArg pos (Q.order.apply_symm_apply _)
  change pos (Q.order ((σ) l)) < pos (Q.order ((σ) k)) at h
  rw [ee,ee] at h
  change Q.orderedLie r (Q.projection X : g) k l = 0
  rw [Q.ordered_projection r X]
  split
  next he => rw [hX]; exact hx k l (r.within k l he h)
  next => rfl

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
