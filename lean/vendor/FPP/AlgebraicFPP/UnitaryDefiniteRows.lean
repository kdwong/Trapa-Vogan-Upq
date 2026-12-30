import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteNormalization
import AlgebraicFPP.UnitarySpectralCalculation

/-! The two definite rows of a block as a partition of its set of axes. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)
open SpectralPolynomial.MatrixUnit
variable (r : Bool) (k : Fin d.length)
local notation "D" => d.axisDecomposition r
local notation "J" => (d.axisDecomposition r).piece k
local notation "n" => blockRowSize (!r) (d.block k)
local notation "m" => blockRowSize r (d.block k)

def definiteRowAxis (s : Bool) (i : Fin (blockRowSize s (d.block k))) : ↥(J).axes :=
  ⟨⟨k,s,i⟩,(D).mem_piece.mpr rfl⟩

theorem definiteRowAxis_injective (s : Bool) : Function.Injective (d.definiteRowAxis r k s) := by
  intro i j e
  exact Fin.ext (congrArg (fun a ↦ a.val.2.2.val) e)

def axisRows : Rows (↥(J).axes) (n) (m) := by
  refine ⟨Equiv.ofBijective (Sum.elim (d.definiteRowAxis r k (!r)) (d.definiteRowAxis r k r)) ⟨?_,?_⟩⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (d.definiteRowAxis_injective r k _ h)
    · have e : (!r) = r := congrArg (fun a ↦ a.val.2.1) h
      cases r <;> contradiction
    · have e : r = (!r) := congrArg (fun a ↦ a.val.2.1) h
      cases r <;> contradiction
    exact congrArg Sum.inr (d.definiteRowAxis_injective r k _ h)
  rintro ⟨⟨l,s,i⟩,hi⟩
  have e : l = k := (D).mem_piece.mp hi
  subst l
  rcases (show s = (!r) ∨ s = r by cases r <;> cases s <;> simp) with h|h
  · subst s
    exact ⟨.inl i,rfl⟩
  subst s
  exact ⟨.inr i,rfl⟩

theorem axisRows_src (i : Fin (n)) :
    (d.axisRows r k).src i = d.definiteRowAxis r k (!r) i := rfl

theorem axisRows_dst (i : Fin (m)) :
    (d.axisRows r k).dst i = d.definiteRowAxis r k r i := rfl

theorem axisRows_partition :
    (d.axisRows r k).sources = (J).part ((D).rowSet k false) ∧
    (d.axisRows r k).targets = (J).part ((D).rowSet k true) := by
  let L := d.axisRows r k
  have h₁ (i : Fin (n)) : (D).row (L.src i).val = false := by
    change decide ((!r) = r) = false
    cases r <;> decide
  have h₂ (i : Fin (m)) : (D).row (L.dst i).val = true := by
    change decide (r = r) = true
    simp
  change L.sources = _ ∧ L.targets = _
  constructor <;> ext u <;> rw [Cut.mem_part,Decomposition.mem_row] <;>
    obtain ⟨i|i,rfl⟩ := L.equiv.surjective u
  · change L.src i ∈ L.sources ↔ _ ∧ (D).row (L.src i).val = _
    simp [h₁]
    exact (D).mem_piece.mp (L.src i).property
  · change L.dst i ∈ L.sources ↔ _ ∧ (D).row (L.dst i).val = _
    simp [h₂]
  · change L.src i ∈ L.targets ↔ _ ∧ (D).row (L.src i).val = _
    simp [h₁]
  change L.dst i ∈ L.targets ↔ _ ∧ (D).row (L.dst i).val = _
  simp [h₂]
  exact (D).mem_piece.mp (L.dst i).property

end UnitaryBlockDatum

end ClassicalFPP
