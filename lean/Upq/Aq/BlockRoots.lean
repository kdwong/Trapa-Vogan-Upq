import Upq.Aq.CompactInduced
import Upq.Aq.BlockBounds

/-! # A prescribed compact type forces the middle degree -/

noncomputable section
open ClassicalFPP CategoryTheory TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.UnitaryMatrixCoordinates
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 350000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  (Q : G.coords.BlockInductionCoordinates d B H)

open Finset LieCochain UnitaryBlockDatum UnitarySection
local notation "I" => stage (G := G) Q
local notation "ι" => Fin (p+q)

/-- The grading element acts on the k-th summand by k. -/
def grading (d : UnitaryBlockDatum p q) (k : Fin d.length) : ℂ := k.val

theorem increasing (d : UnitaryBlockDatum p q) :
    Monotone fun k ↦ (grading d k).re := by
  intro i j h
  simpa [grading] using (show i.val ≤ j.val from h)

theorem positive_roots (d : UnitaryBlockDatum p q) :
    (univ.filter (fun a ↦ 0 < (weight (d := d) (grading d) a).re)).card =
      d.inductionDegree := by
  let e := finSumFinEquiv (m := p) (n := q)
  rw [card_filter,← Equiv.sum_comp (e.prodCongr e)]
  simp only [inductionDegree,card_filter,Fintype.sum_prod_type,Fintype.sum_sum_type,
    e,Equiv.prodCongr_apply,Prod.map,weight,Function.comp_apply,grading,coordinateBlock,row,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,ite_true,
    Bool.false_eq_true,Bool.true_eq_false,ite_false,Complex.zero_re,lt_self_iff_false,
    Complex.sub_re,Complex.natCast_re,sub_pos,Nat.cast_lt,Fin.lt_def,sum_const_zero,
    add_zero,zero_add]

theorem zero_slot (a : ι × ι) (h : (weight (d := d) (grading d) a).re = 0) :
    quotient Q (Matrix.stdBasis ℂ (ι) (ι) a) = 0 := by
  obtain ⟨i,j⟩ := a
  rw [Matrix.stdBasis_eq_single]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply ((I).mem_compactLeviImage _).mpr
  change (Rows.unit G i j).val ∈ LinearMap.range Q.ambientPair.inclusion.toLinearMap
  obtain ⟨Y,hY⟩ := (Rows.unit G i j).property
  have e : G.pair.inclusion Y = (Rows.unit G i j).val := hY
  rw [← e,(Q.compact_block Y),e]
  apply (Q.levi_entries _).mpr
  intro k l hkl
  rw [Rows.unit_matrix]
  split_ifs <;> try rfl
  rename_i he hx
  obtain ⟨rfl,rfl⟩ := hx
  have hr : row p q i = row p q j := by
    rw [← row_criterion (q := q),← row_criterion (q := q)] at he
    revert he
    cases row p q i <;> cases row p q j <;> simp
  apply False.elim
  apply hkl
  apply Fin.ext
  simpa [weight,hr,grading,sub_eq_zero] using h

end Upq.Aq.BlockInduction
end
