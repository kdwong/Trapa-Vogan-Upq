import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Finite torus characters determined by traces of diagonal operators -/

noncomputable section
open Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type}

abbrev RingOf (α : Type) := AddMonoidAlgebra ℤ (α → ℤ)

abbrev Tests (α : Type) := List (α × ℂ)

def evaluate (l : Tests α) (x : α → ℤ) : ℂ :=
  (l.map fun t ↦ (x t.1 : ℂ) + t.2).prod

def moment (l : Tests α) : RingOf α →+ ℂ where
  toFun F := F.coeff.sum fun x c ↦ (c : ℂ) * evaluate l x
  map_zero' := by simp
  map_add' F G := by
    rw [AddMonoidAlgebra.coeff_add,Finsupp.sum_add_index']
    · intros; simp
    · intros; simp [add_mul]

theorem moment_single (l : Tests α) (x : α → ℤ) (c : ℤ) :
    moment l (AddMonoidAlgebra.single x c) = (c:ℂ) * evaluate l x := by
  change (AddMonoidAlgebra.single x c).coeff.sum (fun y d ↦ (d:ℂ) * evaluate l y) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

private theorem separates (x : α → ℤ) (s : Finset (α → ℤ)) (hx : x ∉ s) :
    ∃ l : Tests α, evaluate l x ≠ 0 ∧ ∀ y ∈ s, evaluate l y = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [evaluate],by simp⟩
  | @insert y s hy ih =>
    obtain ⟨hn,h⟩ := not_or.mp (mt mem_insert.mpr hx)
    obtain ⟨l,hl,he⟩ := ih h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hh : (x i:ℂ) - y i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
    refine ⟨(i,-(y i:ℂ)) :: l,?_,?_⟩
    · simpa [evaluate,sub_eq_add_neg] using mul_ne_zero hh hl
    intro z hz
    rcases mem_insert.mp hz with rfl|hs
    · simp [evaluate]
    · change _ * evaluate l z = 0
      rw [he _ hs,mul_zero]

theorem moment_ext {F G : RingOf α} (h : ∀ l, moment l F = moment l G) : F = G := by
  suffices hz : ∀ H : RingOf α, (∀ l, moment l H = 0) → H = 0 from
    sub_eq_zero.mp (hz (F-G) (fun l ↦ by rw [map_sub,h,sub_self]))
  intro H he
  ext x
  by_cases hx : x ∈ H.coeff.support
  · obtain ⟨l,hl,hv⟩ := separates x _ (notMem_erase x H.coeff.support)
    have hh := he l
    change ∑ y ∈ H.coeff.support, (H.coeff y : ℂ) * evaluate l y = 0 at hh
    rw [sum_eq_single_of_mem x hx (fun y hy hxy ↦ by
      rw [hv _ (mem_erase.mpr ⟨hxy,hy⟩),mul_zero])] at hh
    simpa using (mul_eq_zero.mp hh).resolve_right hl
  simpa using Finsupp.notMem_support_iff.mp hx

def translate (x : α → ℤ) (l : Tests α) : Tests α :=
  l.map fun a ↦ (a.1,(x a.1 : ℂ) + a.2)

theorem moment_translate (F : RingOf α) (x : α → ℤ) (l : Tests α) :
    moment l (F * AddMonoidAlgebra.single x 1) = moment (translate x l) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul,map_add,map_add,hf,hg]
  | single w c =>
    simp [AddMonoidAlgebra.single_mul_single,moment_single,evaluate,translate,Function.comp_def,add_assoc]

variable [Fintype α] [DecidableEq α]
def shift (δ : ℤ) (s : α → Bool) (i : α) : ℤ := δ * (s i).toNat

/-- The torus character of the exterior power of the defining
representation or its dual, for δ equal to 1 or -1 respectively. -/
def exterior (δ : ℤ) (m : ℕ) : RingOf α :=
  ∑ s : α → Bool, if (∑ i, (s i).toNat) = m then
    AddMonoidAlgebra.single (shift δ s) 1 else 0


end Upq.Aq.Pf.WeylTensor
end
