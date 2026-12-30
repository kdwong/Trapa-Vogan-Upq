import Upq.DeleteFirst
import Upq.FixedSuffix
import Upq.DirectMixed
import Upq.CounterTop

/-! # Reduction of Proposition 10.2 to changes crossing the marked row -/

noncomputable section
open Multiset
namespace Upq.Angular.Opposition
variable {n : ℕ} {D R : Rows} {x : Row} {A : Order n}

/-- The data at an angular cut with the marked row last among its equals. -/
structure LowerCut (A : Order n) (x : Row) (D R : Rows) : Prop where
  present : A.Presents (D+R)
  left : ∀ y ∈ D, x.γ ≤ y.γ
  right : Below x.γ R
  extreme : Extreme x.dual (dual (D+R))
  full : tests (x ::ₘ (D+R))
  leftTests : tests (dual D)
  leftPoly : auxiliary (dual D) (1-x.u)
  rightTests : tests R

theorem lower_faces (hl : ∀ y ∈ D, x.γ ≤ y.γ) (hr : Below x.γ R)
    (he : Extreme x.dual (dual (D+R))) (ht : tests (x ::ₘ (D+R))) :
    tests (dual D) ∧ auxiliary (dual D) (1-x.u) ∧ tests R := by
  have hc : Cut (x ::ₘ D) R := by
    intro y hy z hz
    rcases mem_cons.mp hy with rfl|hy
    · exact hr z hz
    · exact (hr z hz).trans_le (hl y hy)
  have hs : tests ((x ::ₘ D)+R) := by rwa [cons_add]
  have hs' : tests (dual ((x ::ₘ D)+R)) := (dual_tests ((x ::ₘ D)+R)).mpr hs
  rw [dual_add,add_comm] at hs'
  have h₁ : tests (dual (x ::ₘ D)) := (dual_tests (x ::ₘ D)).mpr (tests_left hc hs)
  rw [dual_cons] at h₁
  have h₂ : AtMost x.dual.γ (dual D) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have h := hl z hz
    simp only [Row.γ,Row.dual] at h ⊢
    omega
  rw [dual_add] at he
  obtain ⟨h₃,h₄⟩ := delete_first (he.mono (le_add_right _ _)) h₂ h₁
  rw [show x.dual.v+1 = 1-x.u by simp only [Row.dual]; omega] at h₄
  exact ⟨h₃,h₄,tests_from_dual (tests_left hc.dual hs')⟩

theorem deletion_reduction
    (cross : ∀ {n : ℕ} {A : Order n} {x D R}, LowerCut A x D R →
      ∀ {i j : Fin n}, i < j → x.γ ≤ A.γ i → A.γ j < x.γ →
      ∀ {L : Space n}, L.Simple (A.γ + box i - box j) → A.Nonnegative L) :
    oneSigns.DeleteTests := by
  intro x D he ht
  obtain ⟨P,Q,rfl,hp,hq⟩ := upper_part x D
  have hl : ∀ y ∈ dual Q, x.dual.γ ≤ y.γ := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have h := hq z hz
    simp only [Row.γ,Row.dual] at h ⊢
    omega
  have hr : Below x.dual.γ (dual P) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have h := hp z hz
    simp only [Row.γ,Row.dual] at h ⊢
    omega
  have hc : Cut (dual Q) (dual P) := fun y hy z hz ↦ (hr z hz).trans_le (hl y hy)
  have he' : Extreme x.dual.dual (dual (dual Q + dual P)) := by
    rwa [Row.dual_dual,dual_add,dual_dual,dual_dual,add_comm]
  have ht' : tests (x.dual ::ₘ (dual Q + dual P)) := by
    rw [add_comm,← dual_add,← dual_cons,dual_tests]
    exact ht
  obtain ⟨h₁,h₂,h₃⟩ := lower_faces hl hr he' ht'
  apply tests_from_dual
  rw [dual_add,add_comm]
  intro n A ha δ hd L hL
  obtain ⟨_,i,j,hij,rfl⟩ := hd
  rcases lt_or_ge (A.γ i) x.dual.γ with hi|hi
  · exact fixed_prefix hc h₃ ha hij (fun y hy ↦ hi.trans_le (hl y hy)) hL
  rcases lt_or_ge (A.γ j) x.dual.γ with hj|hj
  · exact cross (A := A) (x := x.dual) (D := dual Q) (R := dual P)
      ⟨ha,hl,hr,he',ht',h₁,h₂,h₃⟩ hij hi hj hL
  · exact fixed_suffix hc (tests_from_dual h₁) ha hij (fun y hy ↦ (hr y hy).trans_le hj) hL

end Upq.Angular.Opposition
