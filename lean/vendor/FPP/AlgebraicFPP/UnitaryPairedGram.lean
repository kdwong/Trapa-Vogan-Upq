import AlgebraicFPP.UnitaryPairedSlots

/-! The definite matrix units in the eigenspaces of the split Hermitian form. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k

open private ClassicalFPP.SectionFour.unitarySplitGram_reflected_entry
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

theorem gram_basis (x : I) (h : d.mirror o x ≠ x) :
    (G) *ᵥ Pi.single x 1 = Pi.single (d.mirror o x) 1 ∧
      Pi.single x 1 ᵥ* (G) = Pi.single (d.mirror o x) 1 := by
  have he : (G) x (d.mirror o x) = 1 :=
    ClassicalFPP.SectionFour.unitarySplitGram_reflected_entry o x h
  have hr := d.splitGram_pair o x
  rw [he,one_mul] at hr
  rw [Matrix.mulVec_single_one,Matrix.single_one_vecMul]
  constructor
  · ext y
    change (G) y x = _
    by_cases e : y = d.mirror o x
    · rw [e,hr,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne e,d.splitGram_off]
    intro hx
    exact e ((d.mirror_involutive o y).symm.trans (congrArg (d.mirror o) hx.symm))
  ext y
  change (G) x y = _
  by_cases e : y = d.mirror o x
  · rw [e,he,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e,d.splitGram_off _ _ _ e]

theorem gram_vector {s : ℂ} (hs : s*s = 1) (i : Fin (r)) :
    (G) *ᵥ ((a₀).vector s i) = s • (a₀).vector s i ∧
      (a₀).vector s i ᵥ* (G) = s • (a₀).vector s i := by
  have h := gram_basis d o ((a₀).first i)
    (by rw [mirror_first]; exact ((a₀).separate i i).symm)
  have h' := gram_basis d o ((a₀).last i)
    (by rw [mirror_last]; exact (a₀).separate i i)
  rw [mirror_first] at h
  rw [mirror_last] at h'
  simp only [PairedAxes.vector,mulVec_add,mulVec_smul,add_vecMul,smul_vecMul,
    h.1,h.2,h'.1,h'.2,smul_add,smul_smul,hs,one_smul,add_comm,and_self]

theorem gram_unit {s t : ℂ} (hs : s*s = 1) (ht : t*t = 1) (i j : Fin (r)) :
    (G) * (a₀).unit s t i j = s • (a₀).unit s t i j ∧
      (a₀).unit s t i j * (G) = t • (a₀).unit s t i j := by
  rw [PairedAxes.unit,mul_smul_comm,smul_mul_assoc,mul_vecMulVec,vecMulVec_mul,
    (gram_vector d o k hs i).1,(gram_vector d o k ht j).2,smul_vecMulVec,vecMulVec_smul]
  exact ⟨smul_comm _ _ _,smul_comm _ _ _⟩

theorem compact_unit {s : ℂ} (hs : s*s = 1) (i j : Fin (r)) :
    (G) * (a₀).unit s s i j * (G) = (a₀).unit s s i j := by
  obtain ⟨h,h'⟩ := gram_unit d o k hs hs i j
  rw [h,smul_mul_assoc,h',smul_smul,hs,one_smul]

end UnitaryDeterminant

end ClassicalFPP
