import AlgebraicFPP.UnitaryDefiniteAxes
import AlgebraicFPP.UnitaryBlockWeights
import AlgebraicFPP.UnitaryRowSupport

/-! The definite axes of the split Gram matrix indexed by the original two rows. -/
noncomputable section
open Matrix ClassicalFPP.UnitaryRows
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
local notation "I" => Fin (p+q)

/-- Number the definite axes in their original compact rows. -/
def axisIndex : d.DefiniteAxis → I
  | ⟨k,true,i⟩ => finSumFinEquiv (.inl (rowAxis d.topBlock k (hd.2.2.1 k) i))
  | ⟨k,false,i⟩ => finSumFinEquiv (.inr (rowAxis d.bottomBlock k (hd.2.2.2.1 k) i))

theorem axisIndex_block (a : d.DefiniteAxis) :
    d.coordinateBlock (d.axisIndex hd a) = a.1 := by
  rcases a with ⟨k,(_|_),i⟩ <;>
    simp only [axisIndex,coordinateBlock,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,rowAxis_block]

theorem axisIndex_row (a : d.DefiniteAxis) :
    UnitarySection.row p q (d.axisIndex hd a) = !a.2.1 := by
  rcases a with ⟨k,(_|_),i⟩ <;>
    simp [axisIndex,UnitarySection.row]

private theorem rowAxis_inj {m n r : ℕ} (b : Fin m → Fin n) (k : Fin n)
    (hk : (Finset.univ.filter fun i ↦ b i = k).card = r) :
    Function.Injective (rowAxis b k hk) := by
  intro i j h
  exact ((Finset.univ.filter fun t ↦ b t = k).orderIsoOfFin hk).injective (Subtype.ext h)

private theorem rowAxis_range {m n : ℕ} (b : Fin m → Fin n) (s : Fin n → ℕ)
    (hk : ∀ k, (Finset.univ.filter fun i ↦ b i = k).card = s k) (j : Fin m) :
    ∃ i, rowAxis b (b j) (hk (b j)) i = j := by
  let e := (Finset.univ.filter fun i ↦ b i = b j).orderIsoOfFin (hk (b j))
  obtain ⟨i,hi⟩ := e.surjective ⟨j,by simp⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem axisIndex_bijective : Function.Bijective (d.axisIndex hd) := by
  constructor
  · rintro ⟨k,r,i⟩ ⟨l,s,j⟩ h
    have h₁ : k = l := (d.axisIndex_block hd ⟨k,r,i⟩).symm.trans
      ((congrArg d.coordinateBlock h).trans (d.axisIndex_block hd ⟨l,s,j⟩))
    have h₂ : (!r) = !s := (d.axisIndex_row hd ⟨k,r,i⟩).symm.trans
      ((congrArg (UnitarySection.row p q) h).trans (d.axisIndex_row hd ⟨l,s,j⟩))
    have h₃ : r = s := by simpa using congrArg Bool.not h₂
    subst l
    subst s
    cases r
    · have e := rowAxis_inj d.bottomBlock k (hd.2.2.2.1 k)
        (Sum.inr.inj ((finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).injective h))
      cases e
      rfl
    have e := rowAxis_inj d.topBlock k (hd.2.2.1 k) (Sum.inl.inj ((finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).injective h))
    cases e
    rfl
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ I).surjective i
  rcases j with j|j
  · obtain ⟨i,hi⟩ := rowAxis_range d.topBlock (fun k ↦ (d.block k).topSize) hd.2.2.1 j
    exact ⟨⟨d.topBlock j,true,i⟩,congrArg (fun j ↦ finSumFinEquiv (Sum.inl j : Fin p ⊕ Fin q)) hi⟩
  obtain ⟨i,hi⟩ := rowAxis_range d.bottomBlock (fun k ↦ (d.block k).bottomSize) hd.2.2.2.1 j
  exact ⟨⟨d.bottomBlock j,false,i⟩,congrArg (fun j ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)) hi⟩

def axisEquiv : d.DefiniteAxis ≃ I :=
  Equiv.ofBijective (d.axisIndex hd) (d.axisIndex_bijective hd)

end UnitaryBlockDatum

end ClassicalFPP
