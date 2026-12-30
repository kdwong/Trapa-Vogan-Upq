import Upq.Aq.ShiftPositive
import Upq.PairStability
import Upq.RotateSymmetric

/-! # Moving the determinant character past the dual position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

namespace Space
variable {x y : (L.contragredient.source d).V} (L)

section
theorem minus_dual (i j : Fin n) (v : L.Bundle) :
    L.minus.contragredient.E i j v = L.contragredient.minus.E i j v := by
  apply L.bundle_ext
  intro k
  change L.minus.component k (L.minus.contragredient.E i j v) =
    L.component k ((L.contragredient.twist (-1)).E i j v)
  rw [contragredient_apply,twist_apply,twist_apply,map_add,map_smul,contragredient_apply,
    add_sub_right_comm]
  rfl

def carry (L : Space n) (d : ℕ) :
    (L.contragredient.source d).V →ₗ[ℂ] (L.minus.carried d).V :=
  powerMap (L := L.contragredient.minus) (M := L.minus.contragredient) LinearMap.id d

theorem carry_entry (x : (L.contragredient.source d).V) (I : Indices d n) :
    L.minus.contragredient.entry I (L.carry d x) = L.contragredient.minus.entry I x :=
  power_entry (L := L.contragredient.minus) (M := L.minus.contragredient) LinearMap.id _ _

theorem carry_equiv (d : ℕ) (i j : Fin n) (x : (L.contragredient.source d).V) :
    (L.minus.carried d).E i j (L.carry d x) = L.carry d ((L.contragredient.source d).E i j x) :=
  power_equiv (L := L.contragredient.minus) (M := L.minus.contragredient)
    LinearMap.id L.minus_dual d i j x

theorem carry_position (A : Order n) (i : Fin (d+1)) (z : ℝ)
    (x : (L.contragredient.source (d+1)).V) :
    A.position L.minus.contragredient i z (L.carry (d+1) x) =
    L.carry (d+1) (A.position L.contragredient.minus i z x) :=
  power_position (L := L.contragredient.minus) (M := L.minus.contragredient)
    LinearMap.id L.minus_dual _ _ _ _

def carryEmbedding (d : ℕ) : Embedding (L.contragredient.source d) (L.minus.carried d) where
  f := L.carry d
  equiv := L.carry_equiv d
  isometry x y := by
    rw [L.contragredient.minus.power_inner x,L.minus.contragredient.power_inner]
    exact sum_congr rfl fun i _ ↦ by rw [carry_entry,carry_entry]

theorem carry_fused (A : Order n) (x : (L.contragredient.source d).V) (a : ℤ) :
    A.fused L.minus.contragredient a (-1) d (L.carry d x) =
    L.carry d (A.fused L.contragredient.minus a (-1) d x) :=
  power_fused (L := L.contragredient.minus) (M := L.minus.contragredient)
    LinearMap.id L.minus_dual _ _ _ _

theorem carry_pair (hl : L.Rational) (A : Order n) (a : ℤ)
    (x y : (L.contragredient.source d).V) :
    ⟪x,Order.Shift.form A L.contragredient a d y⟫_ℂ =
    ⟪L.carry d x,A.H (L.minus.carried d)
      (A.fused L.minus.contragredient a (-1) d (L.carry d y))⟫_ℂ := by
  rw [carry_fused,opposition_map ((hl.contragredient.twist (-1)).power d)
    ((hl.twist (-1)).contragredient.power d) _ (L.carry_equiv d)]
  exact ((L.carryEmbedding d).isometry x _).symm

variable {L}
theorem carry_weight (hx : x ∈ (L.contragredient.source d).weight γ) :
    L.carry d x ∈ (L.minus.carried d).weight γ :=
  map_weight _ (L.carry_equiv d) hx

theorem carry_signed (hx : L.contragredient.minus.Signed (d := d) (-1) x) :
    L.minus.contragredient.Signed (d := d) (-1) (L.carry d x) :=
  power_signed (L := L.contragredient.minus) (M := L.minus.contragredient) LinearMap.id hx
end

/-! ## Transposition of the extra exterior position -/

abbrev twiceDual (L : Space n) := L.contragredient.contragredient

def putCup (d : ℕ) : (L.contragredient.source d).V →ₗ[ℂ] (L.tripleDual.source d).V :=
  powerMap (L := L.contragredient.minus) (M := L.tripleDual.minus) L.contragredient.cup d

def takeCap (d : ℕ) : (L.tripleDual.source d).V →ₗ[ℂ] (L.contragredient.source d).V :=
  powerMap (L := L.tripleDual.minus) (M := L.contragredient.minus) L.bendOut d

def freeCup (d : ℕ) : (L.contragredient.source d).V →ₗ[ℂ] (L.twiceDual.source (d+1)).V :=
  L.twiceDual.restoreExtra d ∘ₗ L.putCup d

def freeCap (d : ℕ) : (L.twiceDual.source (d+1)).V →ₗ[ℂ] (L.contragredient.source d).V :=
  L.takeCap d ∘ₗ L.twiceDual.rotateExtra d

theorem putCup_entry (x : (L.contragredient.source d).V) (I : Indices d n) :
    L.tripleDual.minus.entry I (L.putCup d x) = L.contragredient.cup (L.contragredient.minus.entry I x) :=
  power_entry (L := L.contragredient.minus) (M := L.tripleDual.minus) L.contragredient.cup _ _

theorem takeCap_entry (x : (L.tripleDual.source d).V) (I : Indices d n) :
    L.contragredient.minus.entry I (L.takeCap d x) = L.bendOut (L.tripleDual.minus.entry I x) :=
  power_entry (L := L.tripleDual.minus) (M := L.contragredient.minus) L.bendOut _ _

theorem freeCup_entry (x : (L.contragredient.source d).V) (I : Indices d n) (p k j : Fin n) :
    L.component j (L.contragredient.component k
      (L.twiceDual.minus.entry (Fin.cons p I) (L.freeCup d x))) =
    if p = k then L.component j (L.contragredient.minus.entry I x) else 0 := by
  rw [freeCup,comp_apply,entry_cons,restoreExtra_entry]
  change L.entry3 p k j (L.tripleDual.minus.entry I (L.putCup d x)) = _
  rw [putCup_entry,entry3_cup]

theorem freeCap_entry (x : (L.twiceDual.source (d+1)).V) (I : Indices d n) (k : Fin n) :
    L.component k (L.contragredient.minus.entry I (L.freeCap d x)) =
    ∑ p, L.component p (L.contragredient.component k
      (L.twiceDual.minus.entry (Fin.cons p I) x)) := by
  rw [freeCap,comp_apply,takeCap_entry,bendOut_apply]
  apply sum_congr rfl
  intro p _
  change L.entry3 p k p (L.twiceDual.defining.minus.entry I (L.twiceDual.rotateExtra d x)) = _
  rw [entry3_apply,rotateExtra_component,entry_cons]

theorem freeCap_swap (x : (L.contragredient.source d).V) (i : Fin d) :
    L.carry d (L.freeCap d (L.twiceDual.minus.shuffle (swap 0 i.succ) (L.freeCup d x))) =
    L.minus.link i (L.carry d x) := by
  apply L.minus.contragredient.entries_ext
  intro I
  rw [carry_entry,link_entry]
  apply L.bundle_ext
  intro k
  rw [freeCap_entry]
  have he (p) : L.component p (L.contragredient.component k (L.twiceDual.minus.entry
      (Fin.cons p I) (L.twiceDual.minus.shuffle (swap 0 i.succ) (L.freeCup d x)))) =
      if I i = k then L.component p (L.contragredient.minus.entry (Function.update I i p) x)
        else 0 := by
    rw [entry_shuffle,cons_first_swap,freeCup_entry]
  rw [sum_congr rfl (fun p _ ↦ he p),sum_ite_irrel,sum_const_zero]
  change _ = L.minus.component k (L.minus.insertAt (I i) _)
  rw [insert_apply]
  split
  · apply sum_congr rfl
    intro p _
    rw [L.carry_entry]
    rfl
  · rfl

/-! ## Bending an interchange gives contraction followed by insertion -/

theorem rotate_position (A : Order n) (i : Fin (d+1)) (z : ℝ) (y : (L.source (d+2)).V) :
    L.rotateExtra (d+1) (A.position L.minus i.succ z y) =
    A.position L.defining.minus i z (L.rotateExtra (d+1) y) :=
  A.peel_position L.minus L.defining.minus LinearMap.id
    (fun p q w ↦ (Aq.define_twist L (-1) p q w).symm) i z y

theorem freeCup_position (A : Order n) (i : Fin (d+1)) (z : ℝ)
    (x : (L.contragredient.source (d+1)).V) :
    A.position L.twiceDual.minus i.succ z (L.freeCup (d+1) x) =
    L.freeCup (d+1) (A.position L.contragredient.minus i z x) := by
  apply L.twiceDual.rotate_injective (d+1)
  rw [L.twiceDual.rotate_position,freeCup,comp_apply,comp_apply,L.twiceDual.rotate_restore,L.twiceDual.rotate_restore]
  exact power_position (L := L.contragredient.minus) (M := L.tripleDual.minus)
    L.contragredient.cup (minus_equiv _ L.contragredient.cup_eqv) A i z x

theorem freeCap_link (A : Order n) (i : Fin (d+1)) (z : ℝ)
    (x : (L.contragredient.source (d+1)).V) :
    L.carry (d+1) (L.freeCap (d+1) (A.P (L.twiceDual.source (d+1)) z
      (L.twiceDual.minus.shuffle (swap 0 i.succ) (L.freeCup (d+1) x)))) =
    L.minus.link i (A.position L.minus.contragredient i z (L.carry (d+1) x)) := by
  have he := A.position_shuffle L.twiceDual.minus (swap 0 i.succ) i.succ z (L.freeCup (d+1) x)
  rw [swap_apply_right,A.position_first,L.freeCup_position] at he
  rw [← he,L.freeCap_swap,L.carry_position]

end Space

namespace Order

def bentStep (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) (t : ℝ) :
    Module.End ℂ (L.contragredient.source d).V :=
  L.takeCap d ∘ₗ A.advance L.twiceDual a d t ∘ₗ L.putCup d

def bentMain (A : Order n) (L : Space n) (d : ℕ) (z : ℝ) :
    Module.End ℂ (L.contragredient.source d).V :=
  L.freeCap d ∘ₗ A.P (L.twiceDual.source d) z ∘ₗ L.freeCup d

theorem bent_expand (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) (t : ℝ)
    (x : (L.contragredient.source d).V) :
    A.bentStep L a d t x =
    ((t:ℂ)+d-1) • A.bentMain L d (a+t) x +
      ∑ i : Fin d, L.freeCap d (A.P (L.twiceDual.source d) (a+t)
        (L.twiceDual.minus.shuffle (swap 0 i.succ) (L.freeCup d x))) := by
  change L.freeCap d (A.P (L.twiceDual.source d) (a+t)
    (rMatrix L.twiceDual.minus d t (L.freeCup d x))) = _
  rw [rMatrix_apply,swaps_apply,map_add,map_smul,map_sum,map_add,map_smul,map_sum]
  rfl

theorem bent_last (A : Order n) (L : Space n) (a : ℤ)
    (x : (L.contragredient.source (d+1)).V) :
    L.carry (d+1) (A.bentStep L a (d+1) (-(d:ℝ)) x) =
      ∑ i : Fin (d+1), L.minus.link i
        (A.position L.minus.contragredient i (a-d) (L.carry (d+1) x)) := by
  rw [bent_expand,Complex.ofReal_neg,Complex.ofReal_natCast,Nat.cast_succ,
    show -(d:ℂ)+(d+1)-1 = 0 by ring,zero_smul,zero_add,map_sum,← sub_eq_add_neg]
  exact sum_congr rfl fun _ _ ↦ L.freeCap_link _ _ _ _

section
/-! ## Contraction of the final alternating slot, equation (126) -/

variable {x y : (L.carried (d+1)).V}

theorem cap_negative (A : Order n) (L : Space n) (a : ℤ) (x : (L.carried (d+1)).V) :
    L.pairCap d (A.others L.contragredient a d x) =
    A.fused L a (-1) d (L.pairCap d x) := by
  rw [cap_peel,cap_peel]
  exact A.peel_others L.contragredient L L.cap L.cap_eqv a x

def contractedExterior (A : Order n) (L : Space n) (d : ℕ) (a : ℤ) :=
  L.pairCap d ∘ₗ A.P (L.carried d) (a-d)

theorem contractedExterior_alt (A : Order n) (a : ℤ)
    (hs : L.contragredient.Signed (d := d+1) (-1) x) :
    L.Signed (d := d) (-1) (A.contractedExterior L d a x) := by
  intro i j hij
  have he : swap i.succ j.succ 0 = 0 :=
    swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  rw [contractedExterior,comp_apply,← pairCap_swap,L.contragredient.shuffle_P he,
    hs.negated ((Fin.succ_injective d).ne hij),map_neg,map_neg]
  simp

variable (ha : A.Presents D) (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    (hl : L.Rational) (hx : x ∈ (L.carried (d+1)).weight A.γ)
    (hs : L.contragredient.Signed (d := d+1) (-1) x)
include ha hp ht hl hx hs

theorem contractedExterior_product :
    L.pairCap d (A.fused L.contragredient a (-1) (d+1) x) =
    A.fused L a (-1) d (A.contractedExterior L d a x) := by
  have he := A.rotate_fused L.contragredient a x
  rw [(fused_symmetry ha hl.contragredient hp ht (.inr rfl) hx hs).permuted,
    hs.permuted,map_smul,map_smul] at he
  have hn : parity (finRotate (d+1)) ≠ 0 := by
    rcases parity_cases (finRotate (d+1)) with h|h <;> simp [h]
  rw [smul_right_injective _ hn he,A.cap_negative]
  rfl

theorem exterior_contracted_pair :
    ⟪L.link 0 (A.position L.contragredient 0 (a-d) x),
      A.H (L.carried (d+1)) (A.fused L.contragredient a (-1) (d+1) x)⟫_ℂ =
    ⟪A.contractedExterior L d a x,A.H (L.power d)
      (A.fused L a (-1) d (A.contractedExterior L d a x))⟫_ℂ := by
  rw [← L.pairCup_Cap,A.position_first,L.pairCup_inner,
    ← opposition_map (hl.contragredient.power _) (hl.power _) _ (L.pairCap_equiv d),
    contractedExterior_product ha hp ht hl hx hs]
  rfl
end

end Order

end Upq.Angular

end
