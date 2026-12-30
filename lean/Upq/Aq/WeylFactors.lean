import Upq.Aq.EulerFormula
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # Inserting one internal noncompact denominator in the compact Euler formula -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine

section
variable {p q : ℕ} {G : UnitaryPair p q}
  {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]

variable (P : Laurent q) (C : α → ℤ) (B : Fin q → ℤ)
  (Y : Torus q) (b : α → ℤ)


abbrev Edges (α : Type) (q : ℕ) := Finset (α × Fin q)
abbrev Weight (α : Type) (q : ℕ) := (α → ℤ) × (Fin q → ℤ)
abbrev Formal (α : Type) (q : ℕ) := AddMonoidAlgebra ℂ (Weight α q)

def internal [Fintype α] : Edges α q := univ.filter fun a : α × Fin q ↦ C a.1 = B a.2

def part (S : Edges α q) (i : α) (j : Fin q) : Rat :=
  if C i = B j ∧ (i,j) ∉ S then 1 else rootFactor (C i) (B j) (Y.y j)

def rational (S : Edges α q) (i : α) (m : ℤ) : Rat :=
  RatFunc.X ^ m * ∏ j, part C B Y S i j

def row (S : Edges α q) (i : α) (m : ℤ) :=
  P.take Y (fun j ↦ B j < C i) (b i) (rational C B Y S i m)

variable {S : Edges α q} {i i' : α} {j : Fin q}

theorem part_same (h : C i = B j) (ha : (i,j) ∉ S) :
    part C B Y S i j = part C B Y (insert (i,j) S) i j *
      (1 - RatFunc.C (Y.y j) / RatFunc.X) := by
  have hx : (RatFunc.X : Rat) ≠ 0 := RatFunc.X_ne_zero
  have hn : (1 - RatFunc.C (Y.y j) / RatFunc.X : Rat) ≠ 0 :=
    sub_ne_zero.mpr fun he ↦ rat_ne _ ((div_eq_one_iff_eq hx).mp he.symm).symm
  rw [part,if_pos ⟨h,ha⟩,part,if_neg (fun hc ↦ hc.2 (mem_insert_self ..)),rootFactor,h]
  simp [inv_mul_cancel₀ hn]

theorem row_same (h : i' ≠ i) (m : ℤ) :
    row P C B Y b (insert (i,j) S) i' m = row P C B Y b S i' m := by
  simp [row,rational,part,h]

theorem split (h : C i = B j) (ha : (i,j) ∉ S) (m : ℤ) :
    rational C B Y S i m = rational C B Y (insert (i,j) S) i m -
      Y.y j • rational C B Y (insert (i,j) S) i (m-1) := by
  have he : (∏ k ∈ univ.erase j, part C B Y S i k) =
      ∏ k ∈ univ.erase j, part C B Y (insert (i,j) S) i k := by
    apply prod_congr rfl
    intro k hk
    simp [part,(mem_erase.mp hk).1]
  have hx : (RatFunc.X : Rat) ≠ 0 := RatFunc.X_ne_zero
  rw [rational,rational,rational,← mul_prod_erase _ _ (mem_univ j),he,
    part_same C B Y h ha,← mul_prod_erase _ _ (mem_univ j),Algebra.smul_def,
    RatFunc.algebraMap_eq_C,zpow_sub₀ hx,zpow_one]
  ring

theorem row_insert (h : C i = B j) (ha : (i,j) ∉ S) (m : ℤ) :
    row P C B Y b S i m = row P C B Y b (insert (i,j) S) i m -
      Y.y j * row P C B Y b (insert (i,j) S) i (m-1) := by
  rw [row,split C B Y h ha,map_sub,map_smul,smul_eq_mul]
  rfl
end

section
variable {p q : ℕ} {G : UnitaryPair p q}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : Laurent q) (C : α → ℤ) (B : Fin q → ℤ)
  (Y : Torus q) (b : α → ℤ)

section
/-! ## Extracting upper coefficients of a finite character times the outer symmetric algebra -/

def value (S : Edges α q) (w : Weight α q) : ℂ :=
  (∏ i, row P C B Y b S i (w.1 i)) * torusPower Y w.2

def coefficient (S : Edges α q) : Formal α q →+ ℂ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) (fun w ↦ value P C B Y b S w.toAdd)

theorem single (S : Edges α q) (w : Weight α q) (c : ℂ) :
    coefficient P C B Y b S (AddMonoidAlgebra.single w c) = c * value P C B Y b S w :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

def negative (a : α × Fin q) : Weight α q :=
  (fun i ↦ if i = a.1 then -1 else 0, fun j ↦ if j = a.2 then 1 else 0)

def factor (a : α × Fin q) : Formal α q :=
  1 - AddMonoidAlgebra.single (negative a) 1

variable {S : Edges α q} {i : α} {j : Fin q}

omit [Fintype α] in
theorem lower (w : Weight α q) :
    torusPower Y (w + negative (i,j)).2 = Y.y j * torusPower Y w.2 := by
  have he (l : Fin q) : Y.y l ^ (w + negative (i,j)).2 l =
      Y.y l ^ w.2 l * (if l = j then Y.y j else 1) := by
    by_cases hj : l = j
    · subst l
      simp [negative,zpow_add₀ (Y.nz j)]
    simp [negative,hj]
  simp only [torusPower,he,prod_mul_distrib]
  simp [mul_comm]

theorem value_insert (w : Weight α q) (h : C i = B j) (ha : (i,j) ∉ S) :
    value P C B Y b S w =
      value P C B Y b (insert (i,j) S) w -
        value P C B Y b (insert (i,j) S) (w + negative (i,j)) := by
  let f := fun S (w : Weight α q) (k : α) ↦ row P C B Y b S k (w.1 k)
  let U := univ.erase i
  let E := insert (i,j) S
  have hs : (∏ k ∈ U, f E w k) = ∏ k ∈ U, f S w k :=
    prod_congr rfl fun _ hk ↦ row_same _ _ _ _ _ (mem_erase.mp hk).1 _
  have ht : (∏ k ∈ U, f E (w + negative (i,j)) k) = ∏ k ∈ U, f E w k := by
    apply prod_congr rfl
    intro k hk
    simp [f,negative,(mem_erase.mp hk).1]
  have hu : (w + negative (i,j)).1 i = w.1 i - 1 := by simp [negative,sub_eq_add_neg]
  change (∏ k, f S w k) * torusPower Y w.2 =
    (∏ k, f E w k) * torusPower Y w.2 -
      (∏ k, f E (w + negative (i,j)) k) * torusPower Y (w + negative (i,j)).2
  rw [lower,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (f E w) (mem_univ i),
    ← mul_prod_erase _ (f E (w + negative (i,j))) (mem_univ i),ht,hs]
  simp only [f,E,hu,row_insert P C B Y b h ha]
  ring
end

/-! ## Cancellation of all the internal noncompact denominator factors -/

theorem coefficient_insert {a : α × Fin q} {S : Edges α q} (h : C a.1 = B a.2)
    (ha : a ∉ S) (F : Formal α q) :
    coefficient P C B Y b S F =
      coefficient P C B Y b (insert a S) (F * factor a) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,add_mul,map_add]
  | single w k =>
    rw [single,factor,mul_sub,mul_one,AddMonoidAlgebra.single_mul_single,mul_one,map_sub,
      single,single,← mul_sub,value_insert P C B Y b w h ha]

def mixed (S : Edges α q) : Formal α q := ∏ a ∈ S, factor a

theorem cancel_aux (S : Edges α q) (hs : S ⊆ internal C B) (F : Formal α q) :
    coefficient P C B Y b ∅ F = coefficient P C B Y b S (F * mixed S) := by
  induction S using Finset.induction_on with
  | empty => simp [mixed]
  | @insert a S ha ih =>
    have he := (mem_filter.mp (hs (mem_insert_self a S))).2
    rw [ih ((subset_insert _ _).trans hs),coefficient_insert P C B Y b he ha,mixed,
      mixed,prod_insert ha,mul_assoc,mul_comm _ (factor a)]

theorem cancel (F : Formal α q) :
    coefficient P C B Y b ∅ F =
      coefficient P C B Y b (internal C B) (F * mixed (internal C B)) :=
  cancel_aux P C B Y b _ (Finset.Subset.refl _) F

theorem active (i : α) (j : Fin q) :
    part C B Y (internal C B) i j = rootFactor (C i) (B j) (Y.y j) := by
  simp [part,internal]

omit [Fintype α] in
theorem inactive (i : α) (j : Fin q) :
    part C B Y ∅ i j =
      if C i < B j then RatFunc.X / RatFunc.C (Y.y j) * (1 - RatFunc.X / RatFunc.C (Y.y j))⁻¹
      else if B j < C i then RatFunc.C (Y.y j) / RatFunc.X * (1 - RatFunc.C (Y.y j) / RatFunc.X)⁻¹
      else 1 := by
  simp only [part,notMem_empty,not_false_eq_true,and_true,rootFactor]
  split_ifs <;> first | omega | rfl
end

end Upq.Aq.Pf.Refine

end
