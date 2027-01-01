import Upq.Aq.CompactTriangle
import Upq.Aq.CompactCoefficients
import Upq.Aq.SortedFactors

/-! # The weight of the inducing vector on a compact Borel subalgebra -/

noncomputable section
open ClassicalFPP
open scoped Classical
namespace Upq.Aq.Blocks.Factors
open Rows
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}
  {Z : Representations.{0} P.pair} {F : Factors P} {μ : Dominant p q} {ξ : F.Types}
local notation "ι" => Fin (p+q)

namespace OrderedShift
variable (o : F.OrderedShift ξ μ)

abbrev order := reorder o.σ o.τ

def label (i : ι) := μ.val.matrixEntry (o.order.symm i) - (P.noncompactWeight i : ℂ)

private theorem label_eq (k) (a : Index (F.r k) (F.s k)) :
    o.label ((F.u k).idx (finSumFinEquiv a)) = (entry (ξ k).val a : ℂ) := by
  rw [label,Parabolic.noncompactWeight,(F.u k).member]
  simp only [(F.u k).rows]
  cases a with
  | inl a =>
    obtain ⟨u,_,hu⟩ := o.upper k
    have he := o.order.symm_apply_eq.mpr (hu a).1.symm
    rw [he,decide_eq_true (first_lt (q := F.s k) a)]
    simp [UnitaryWeight.matrixEntry,first,entry,(hu a).2]
  | inr a =>
    obtain ⟨u,_,hu⟩ := o.lower k
    have he := o.order.symm_apply_eq.mpr (hu a).1.symm
    rw [he,decide_eq_false (not_lt.mpr (le_second (p := F.r k) a))]
    simp [UnitaryWeight.matrixEntry,second,entry,(hu a).2]

private theorem precedes (k) (a b : Index (F.r k) (F.s k))
    (hr : ((F.u k).idx (finSumFinEquiv a)).val < p ↔ ((F.u k).idx (finSumFinEquiv b)).val < p)
    (he : o.order.symm ((F.u k).idx (finSumFinEquiv a)) ≤
      o.order.symm ((F.u k).idx (finSumFinEquiv b))) : Precedes a b := by
  simp only [(F.u k).rows] at hr
  rcases a with a|a <;> rcases b with b|b
  · obtain ⟨u,hm,hu⟩ := o.upper k
    rw [o.order.symm_apply_eq.mpr (hu a).1.symm,o.order.symm_apply_eq.mpr (hu b).1.symm] at he
    exact hm.le_iff_le.mp (Fin.le_def.mpr (Fin.le_def.mp he))
  · exact False.elim ((not_lt.mpr (le_second b)) (hr.mp (first_lt a)))
  · exact False.elim ((not_lt.mpr (le_second a)) (hr.mpr (first_lt b)))
  obtain ⟨u,hm,hu⟩ := o.lower k
  rw [o.order.symm_apply_eq.mpr (hu a).1.symm,o.order.symm_apply_eq.mpr (hu b).1.symm] at he
  exact hm.le_iff_le.mp (Fin.le_def.mpr (Nat.le_of_add_le_add_left
    (show p + (u a).val ≤ p + (u b).val from Fin.le_def.mp he)))

private theorem weight {v : Z.V} (hv : ∀ i, v ∈ Compact.highest (F.units Z i) (ξ i))
    (i j : ι) (hr hb) (he : o.order.symm i ≤ o.order.symm j) :
    Z.action (P.inLevi (P.compactUnit i j hr hb)) v = (if i = j then o.label i else 0) • v := by
  rw [P.compactUnit_levi]
  obtain ⟨k,hk⟩ : ∃ k, P.layout.block i = k := ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := ((F.u k).range i).mpr hk
  obtain ⟨b,rfl⟩ := ((F.u k).range j).mpr (hb.symm.trans hk)
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective b
  simp only [(F.u k).idx.injective.eq_iff,finSumFinEquiv.injective.eq_iff,o.label_eq]
  exact hv k a b (o.precedes k a b hr he)

theorem highest {v : Z.V} (hv : ∀ i, v ∈ Compact.highest (F.units Z i) (ξ i))
    (x : P.compactLevi) (hx : P.triangular o.order x) :
    Z.action (P.inLevi x) v = (∑ i, o.label i * G.coords.lie x.val.val i i) • v := by
  let L : P.compactLevi →ₗ[ℂ] P.levi :=
    { toFun := P.inLevi
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact P.highest_of_units o.order (Z.action.toLinearMap.comp L) v o.label (o.weight hv) x hx

end OrderedShift
end Upq.Aq.Blocks.Factors
end
