import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A signed functional on a type D weight diagram. We use doubled
coordinates. Only reflections in eᵢ-eⱼ and eᵢ+eⱼ are needed, so the
argument also covers rank one with its empty root system. -/

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {n : ℕ}

def reflectPair (i j : Fin n) (s : ℤ) (w : Fin n → ℤ) : Fin n → ℤ :=
  fun k ↦ if k = i then s * w j else if k = j then s * w i else w k

def DDominant (t : Fin n → ℤ) : Prop :=
  ∀ i j, i < j → ∀ s : ℤ, s = 1 ∨ s = -1 → s * t j ≤ t i

def pairing (t w : Fin n → ℤ) := ∑ i, t i * w i

/-- The two standard weight properties of a type D module of highest
weight λ. They will be deduced from the actual Lie algebra weights. -/
structure Diagram (lam : Fin n → ℤ) (W : (Fin n → ℤ) → Prop) : Prop where
  stable : ∀ w, W w → ∀ i j, i < j → ∀ s : ℤ, s = 1 ∨ s = -1 → W (reflectPair i j s w)
  upper : ∀ w, W w → ∀ t, DDominant t → pairing t w ≤ pairing t lam

namespace Diagram

variable {i j : Fin n} {s : ℤ} (hij : i < j) (hs : s = 1 ∨ s = -1)

private theorem sum_two (f g : Fin n → ℤ) (h : i ≠ j)
    (he : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k - ∑ k, g k = f i + f j - (g i + g j) := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset _).erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  have eq : ∑ k ∈ (Finset.univ.erase i).erase j, f k =
      ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact he k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  rw [← Finset.add_sum_erase _ f hi, ← Finset.add_sum_erase _ g hi,
    ← Finset.add_sum_erase _ f hj, ← Finset.add_sum_erase _ g hj, eq]
  ring

include hij hs in
theorem prod_reflect (t : Fin n → ℤ) : ∏ k, reflectPair i j s t k = ∏ k, t k := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset _).erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
  have eq : reflectPair i j s t i * reflectPair i j s t j = t i * t j := by
    rcases hs with rfl | rfl <;> simp [reflectPair, hij.ne', mul_comm]
  rw [← Finset.mul_prod_erase _ (reflectPair i j s t) hi, ← Finset.mul_prod_erase _ t hi,
    ← Finset.mul_prod_erase _ (reflectPair i j s t) hj, ← Finset.mul_prod_erase _ t hj,
    ← mul_assoc, ← mul_assoc, eq]
  congr 1
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  simp [reflectPair, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]

include hij hs in
theorem pairing_reflect (t w : Fin n → ℤ) :
    pairing (reflectPair i j s t) (reflectPair i j s w) = pairing t w := by
  unfold pairing
  apply sub_eq_zero.mp
  rw [sum_two _ _ hij.ne (by intro k h₁ h₂; simp [reflectPair, h₁, h₂])]
  rcases hs with rfl | rfl <;> simp [reflectPair, hij.ne', add_comm]

include hij hs in
theorem abs_reflect (t : Fin n → ℤ) : ∑ k, |reflectPair i j s t k| = ∑ k, |t k| := by
  apply sub_eq_zero.mp
  rw [sum_two _ _ hij.ne (by intro k h₁ h₂; simp [reflectPair, h₁, h₂])]
  rcases hs with rfl | rfl <;> simp [reflectPair, hij.ne', add_comm]

def height (t : Fin n → ℤ) := ∑ k, ((n : ℤ) - k.val) * t k

include hij hs in
theorem height_lt (t : Fin n → ℤ) (ht : t i < s * t j) :
    height t < height (reflectPair i j s t) := by
  apply sub_pos.mp
  unfold height
  rw [sum_two _ _ hij.ne (by intro k h₁ h₂; simp [reflectPair, h₁, h₂])]
  simp only [reflectPair, if_true, if_neg hij.ne']
  have hp : 0 < ((n : ℤ) - i.val - s * (n - j.val)) * (s * t j - t i) :=
    mul_pos (by rcases hs with rfl | rfl <;> simp <;> omega) (sub_pos.mpr ht)
  rcases hs with rfl | rfl <;> linarith

variable {lam : Fin n → ℤ} {W : (Fin n → ℤ) → Prop} (D : Diagram lam W)
include D

/-- Move the functional and the weight together into the dominant
chamber. The product is preserved, including the last sign. -/
theorem dominant_translate {w : Fin n → ℤ} (hw : W w)
    (t : Fin n → ℤ) (ht : ∀ k, |t k| ≤ 1) :
    ∃ u, DDominant u ∧ (∀ k, |u k| ≤ 1) ∧ (∑ k, |u k|) = ∑ k, |t k| ∧
      (∏ k, u k) = ∏ k, t k ∧ pairing t w ≤ pairing u lam := by
  let S := (Finset.Icc (fun _ : Fin n ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ))).filter fun u ↦
    (∑ k, |u k|) = ∑ k, |t k| ∧ (∏ k, u k) = ∏ k, t k ∧
      ∃ v, W v ∧ pairing u v = pairing t w
  have mem {u : Fin n → ℤ} (hu : ∀ k, |u k| ≤ 1) :
      u ∈ Finset.Icc (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ)) :=
    Finset.mem_Icc.mpr ⟨fun k ↦ (abs_le.mp (hu k)).1, fun k ↦ (abs_le.mp (hu k)).2⟩
  have ne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨mem ht, rfl, rfl, w, hw, rfl⟩⟩
  obtain ⟨u, hu, hm⟩ := Finset.exists_max_image S height ne
  obtain ⟨hi, hc, hp, v, hv, he⟩ := Finset.mem_filter.mp hu
  have bound (k) : |u k| ≤ 1 :=
    abs_le.mpr ⟨(Finset.mem_Icc.mp hi).1 k, (Finset.mem_Icc.mp hi).2 k⟩
  have dom : DDominant u := by
    intro i j hij s hs
    by_contra! h
    apply (height_lt hij hs u h).not_ge
    refine hm _ (Finset.mem_filter.mpr ⟨mem ?_, (abs_reflect hij hs u).trans hc,
      (prod_reflect hij hs u).trans hp, _, D.stable v hv i j hij s hs,
      (pairing_reflect hij hs u v).trans he⟩)
    intro k
    have h₁ := bound i
    have h₂ := bound j
    have h₃ := bound k
    rcases hs with rfl | rfl <;> unfold reflectPair <;> split_ifs <;> simp [h₁, h₂, h₃]
  exact ⟨u, dom, bound, hc, hp, he.symm.trans_le (D.upper v hv u dom)⟩

end Diagram
end ClassicalFPP.SectionSeven
