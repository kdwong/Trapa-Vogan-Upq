import Upq.IntervalExchange

/-! # Products restricted to two sets of labels -/

noncomputable section
open LinearMap
namespace Upq.Angular
open Upq.Angular.Order
variable {n a b : ℕ} {f : Fin a → Fin n} {S : Sides n a b}

theorem Order.Crossing.through_injective (h : Function.Injective f) :
    Function.Injective (Crossing.through f) := by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩
  simp only [Crossing.through,Crossing.mk.injEq,h.eq_iff]
  intro e
  exact e

theorem Order.internal_cons (h : Function.Injective f) {c : Crossing a}
    {w : List (Crossing n)} {u : List (Crossing a)}
    (e : (c.through f :: w).filter (Crossing.inside f) = u.map (Crossing.through f)) :
    ∃ v, u = c :: v ∧ w.filter (Crossing.inside f) = v.map (Crossing.through f) := by
  have h₀ : (c.through f).inside f = true := by
    simp [Crossing.through,Crossing.inside,within_true]
  rw [List.filter_cons_of_pos h₀] at e
  cases u with
  | nil => simp at e
  | cons d l =>
    rw [List.map_cons,List.cons.injEq] at e
    exact ⟨l,by rw [Crossing.through_injective h e.1],e.2⟩

theorem Sides.not_left (S : Sides n a b) (k) : within S.left (S.right k) = false := by
  simp [within,fun i ↦ (S.left_right i k).ne]

theorem Sides.not_right (S : Sides n a b) (i) : within S.right (S.left i) = false := by
  simp [within,fun k ↦ (S.left_right i k).ne']

/-- A bilinear map on a highest face, with the contragredient left action. -/
structure IntervalMap (S : Sides n a b) (A : Order n) (L : Space a) (N : Space b)
    (U : Space n) (g : L.V →ₗ[ℂ] N.V →ₗ[ℂ] U.V) : Prop where
  left : ∀ i j p q, U.E (S.left i) (S.left j) (g p q) = -g (L.E j i p) q
  right : ∀ k l p q, U.E (S.right k) (S.right l) (g p q) = g p (N.E k l q)
  weight : ∀ p ∈ L.weight (S.L A).γ, ∀ q ∈ N.weight (S.R A).γ, g p q ∈ U.weight A.γ
  cross : ∀ p ∈ L.weight (S.L A).γ, ∀ q ∈ N.weight (S.R A).γ,
    ∀ i k, U.E (S.left i) (S.right k) (g p q) = 0

end Upq.Angular
