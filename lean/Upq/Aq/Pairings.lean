import Upq.Aq.ByPolynomials
import Upq.Aq.Arrays

/-! # Enumerations of a finite multiset and changes of sign -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}

section
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def ε (σ : Perm α) : ℂ := ((σ.sign:ℤ):ℂ)

@[simp] theorem ε_one : ε (1 : Perm α) = 1 := by simp [ε]
theorem ε_cases (σ : Perm α) : ε σ = 1 ∨ ε σ = -1 := by
  rcases Int.units_eq_one_or σ.sign with h|h <;> simp [ε,h]

@[simp] theorem ε_mul (σ τ : Perm α) : ε (σ*τ) = ε σ * ε τ := by simp [ε]
@[simp] theorem ε_ne (σ : Perm α) : ε σ ≠ 0 := by
  rcases ε_cases σ with h|h <;> simp [h]
@[simp] theorem ε_sq (σ : Perm α) : ε σ * ε σ = 1 := by
  rcases ε_cases σ with h|h <;> simp [h]
@[simp] theorem ε_inv (σ : Perm α) : ε σ⁻¹ = ε σ := by simp [ε]
theorem ε_swap {i j : α} (h : i ≠ j) : ε (swap i j) = -1 := by
  simp [ε,Perm.sign_swap h]
@[simp] theorem ε_sum (σ : Perm α) (τ : Perm β) : ε (σ.sumCongr τ) = ε σ * ε τ := by
  simp [ε,Perm.sign_sumCongr]

end

section
/-! ## The multiset attached to a matching -/

open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}

theorem pair_symm (x y : ℤ) : pair x y = pair y x := by simp [pair,max_comm,min_comm]
theorem pair_eq {x y : ℤ} {u : Angular.Row} : pair x y = u ↔
    x = u.u ∧ y = u.v ∨ x = u.v ∧ y = u.u := by
  have := u.valid
  constructor
  · rintro rfl
    simp only [pair]
    omega
  · intro h
    apply Angular.Row.ext <;> simp only [pair] <;> omega

abbrev upperAt (s : Table q) (i : Fin q) := s (.inl i)
abbrev lowerAt (s : Table q) (i : Fin q) := s (.inr i)

def left (s : Table q) := enum fun i ↦ (upperAt s i).1
def right (s : Table q) := enum fun i ↦ (lowerAt s i).1
def edge (s : Table q) (i : Fin q) := pair (upperAt s i).2 (lowerAt s i).2
def labels (s : Table q) := enum (edge s)

def Rising (s : Table q) := ∀ i, (upperAt s i).1 < (lowerAt s i).1
def Fits (m : Multiset ℤ) (s : Table q) := left s = m ∧ Rising s
def Layout (I : Columns) (s : Table q) := enum s = cells 0 I
def Matches (I : Columns) (s : Table q) := Layout I s ∧ Fits (opens 0 I) s

theorem colors (s : Table q) : left s + right s = (enum s).map Prod.fst := by
  rw [enum_map,enum_sum]
  rfl

theorem pair_entries (f g : α → ℤ) (M : Multiset α) :
    endpoints (M.map fun i ↦ pair (f i) (g i)) = M.map f + M.map g := by
  induction M using Multiset.induction_on with
  | empty => simp [endpoints]
  | @cons i M ih =>
    simp only [Multiset.map_cons,ends_cons,ih,Multiset.cons_add,Multiset.add_cons]
    rcases le_total (g i) (f i) with h|h
    · simp [pair,h,Multiset.cons_swap]
    · simp [pair,h,Multiset.cons_swap]

theorem ends (s : Table q) : endpoints (labels s) = (enum s).map Prod.snd := by
  rw [enum_map,enum_sum,labels,enum]
  unfold edge
  rw [pair_entries]
  rfl

theorem Layout.injective (h : Layout I s) : Function.Injective s := by
  have hn : (enum s).Nodup := h.symm ▸ cells_nodup _ _
  exact fun i j e ↦ (Multiset.nodup_map_iff_inj_on univ.nodup).mp hn i
    (by simp) j (by simp) e

theorem Layout.permute (h : Layout I s) (σ : Perm (Pos q)) : Layout I (s ∘ σ) := by
  rw [Layout,enum_comp,h]

theorem Layout.endpoints (h : Layout I s) : endpoints (labels s) = entries I := by
  rw [ends,h,cells_snd]

theorem Matches.right (h : Matches I s) : right s = closes 0 I := by
  have he := colors s
  rw [h.1,cells_fst,h.2.1] at he
  exact add_left_cancel he

theorem Matches.sig (h : Matches I s) : Signature I q q := by
  have hl := congrArg Multiset.card h.2.1
  have hr := congrArg Multiset.card h.right
  simp only [left,Pf.right,opens_card,closes_card,enum_card,Fintype.card_fin] at hl hr
  exact ⟨hl.symm,hr.symm⟩

theorem Layout.mem (h : Layout I s) (i : Pos q) : s i ∈ cells 0 I := by
  rw [← h]
  exact mem_enum.mpr ⟨_,rfl⟩

theorem layout (hs : Signature I q q) : ∃ s : Table q, Layout I s :=
  enumerate _ (by simp [hs.rank_eq,Pos])
end

end Upq.Aq.Pf

end
