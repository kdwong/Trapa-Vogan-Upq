import AlgebraicFPP.UnitaryBlockHeight
import AlgebraicFPP.Symplectic.FibreRealization

/-! The labelled matrix factors of the unitary inducing Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open PolarRestriction

theorem height_eq (i : Fin (p+q)) (k : Fin d.length) :
    blockHeight d i = (k.val : ℝ) ↔ d.coordinateBlock i = k := by
  rw [blockHeight,Nat.cast_inj,Fin.ext_iff]

/-- Restriction of the defining matrix realization to the block Levi. -/
def blockRealization : Fibre.Realization Q.levi (blockHeight d) where
  matrix := C.lie.toLieHom.comp Q.levi.incl
  inj := fun _ _ h ↦ Subtype.ext (C.lie.injective h)
  support x i j h := (Q.levi_entries x.val).mp x.property i j
    (fun he ↦ h ((height_eq i _).mpr he))
  onto M h := by
    have hm : C.lie.symm M ∈ Q.levi := by
      rw [Q.levi_entries,C.lie.apply_symm_apply]
      exact fun i j hij ↦ h i j (mt (height_eq i _).mp hij)
    exact ⟨⟨_,hm⟩,C.lie.apply_symm_apply _⟩

variable (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
  (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1) (k : Fin d.length)
local notation "m" => (d.block k).topSize + (d.block k).bottomSize

include hs in
theorem slot_height (a : d.SplitSlot) :
    blockHeight d (finSumFinEquiv (σ a)) = (a.1.val : ℝ) := by
  rw [height_eq,UnitaryBlockDatum.coordinateBlock,Equiv.symm_apply_apply,hs]

/-- An enumeration respecting the labels of the inducing parameters
enumerates each individual eigenspace. -/
def blockAxes (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1) :
    Fin (m) ≃ {i // blockHeight d i = (k.val : ℝ)} := by
  refine Equiv.ofBijective
    (fun j ↦ ⟨finSumFinEquiv (σ ⟨k,j⟩),slot_height σ hs ⟨k,j⟩⟩) ⟨?_,?_⟩
  · intro i j he
    have h : (⟨k,i⟩ : d.SplitSlot) = ⟨k,j⟩ :=
      σ.injective (finSumFinEquiv.injective (congrArg Subtype.val he))
    simpa using h
  rintro ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨⟨l,u⟩,rfl⟩ := σ.surjective j
  have he : l = k := Fin.ext (Nat.cast_injective (R := ℝ)
    ((slot_height σ hs ⟨l,u⟩).symm.trans hi))
  subst l
  exact ⟨u,rfl⟩

def blockInclusion (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1) :
    Matrix (Fin (m)) (Fin (m)) ℂ →ₗ⁅ℂ⁆ Q.levi :=
  Q.blockRealization.inclusion (blockAxes σ k hs)

theorem blockInclusion_single (i j : Fin (m)) :
    C.lie (Q.blockInclusion σ k hs (single i j 1)).val =
      single (finSumFinEquiv (σ ⟨k,i⟩)) (finSumFinEquiv (σ ⟨k,j⟩)) 1 := by
  have h := Q.blockRealization.product_single (blockAxes σ k hs) i j
  rw [Q.blockRealization.product_zero] at h
  exact h

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
