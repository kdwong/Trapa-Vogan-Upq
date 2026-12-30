import Upq.InitialBlock

/-! # Preservation of the highest weight equations by the two triangles -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A : Order n} {D : Rows} {L M : Space n}
variable {g : ℕ} {a b : ℤ} {u v : Weight n} {x : L.Bundle} {i j p q : Fin n}


theorem block_outer (hl : L.Rational) (h : A.blockHighest g L.defining x)
    (hq : A.initialLabel g q) (hp : A.earlier p q) (hi : ¬ A.initialLabel g i) :
    L.E p q (∑ j, if A.earlier j i then L.E j i (L.component j x) else 0) = 0 := by
  have hq' : A.earlier q i := Nat.lt_of_lt_of_le hq (le_of_not_gt hi)
  have hp' : A.earlier p i := lt_trans hp hq'
  have hne : p ≠ i := A.σ.symm.injective.ne_iff.mp (ne_of_lt hp')
  have he (j) : L.E p q (L.E j i (L.component j x)) =
      (if q = j then L.E p i (L.component j x) else 0) -
      (if p = j then L.E j i (L.component q x) else 0) := by
    rw [sub_eq_iff_eq_add.mp (hl.bracket p q j i _),if_neg hne,sub_zero,h.component hq hp,
      map_neg,apply_ite (L.E j i),map_zero,sub_eq_add_neg]
  rw [← sum_filter,map_sum]
  simp only [he,sum_sub_distrib,sum_ite_eq,mem_filter,mem_univ,true_and,if_pos hp',if_pos hq',sub_self]

theorem highest_down (hl : L.Rational) (hu : A.successive g u a)
    (h : A.blockHighest g L.defining x) (z : ℝ) :
    A.blockHighest g L.defining (A.down L u z x) := by
  intro p q hq hp
  apply L.bundle_ext
  intro i
  rw [L.defining_apply,map_zero]
  by_cases hi : A.initialLabel g i
  · rw [block_scalar hu h hi,block_scalar hu h hq,map_smul,h.component hq hp]
    split <;> simp
  · have hne : p ≠ i := fun e ↦ hi (e ▸ initial_of_earlier hq hp)
    rw [if_neg hne,add_zero,down_apply,map_sub,map_smul,h.component hq hp,if_neg hne,
      neg_zero,smul_zero,block_outer hl h hq hp hi,sub_zero]

theorem oriented_sum (A : Order n) (hx : x ∈ L.defining.weight (u+v)) (z t : ℝ) :
    A.down L u z x + A.up L v t x = ((z:ℂ)+t-1) • x - omegaF L x := by
  apply L.bundle_ext
  intro i
  have he := (L.mem_weight _ _).mp ((L.defining_weight _ x).mp hx i) i
  simp only [Pi.add_apply,box,Pi.sub_apply,ite_true,Int.cast_sub,Int.cast_add,Int.cast_one,
    sub_smul,add_smul,one_smul] at he
  rw [map_add,down_apply,up_apply,map_sub,map_smul,← A.two_parts L,he]
  module

theorem highest_up (hl : L.Rational) (hu : A.successive g u a)
    (hx : x ∈ L.defining.weight (u+v)) (h : A.blockHighest g L.defining x) (z : ℝ) :
    A.blockHighest g L.defining (A.up L v z x) := by
  intro p q hq hp
  have he := congrArg (L.defining.E p q) (A.oriented_sum hx z z)
  rw [map_add,highest_down hl hu h z _ _ hq hp,zero_add,map_sub,map_smul,
    omegaF_equivariant hl,h p q hq hp,map_zero,smul_zero,sub_zero] at he
  exact he

theorem highest_oriented (hl : L.Rational) (hu : A.successive g u a)
    (hx : x ∈ L.defining.weight (u+v)) (h : A.blockHighest g L.defining x) (z : ℝ) :
    A.blockHighest g L.defining (A.oriented L u v z x) :=
  highest_down hl hu (highest_up hl hu hx h z) z

end Upq.Angular.Order
