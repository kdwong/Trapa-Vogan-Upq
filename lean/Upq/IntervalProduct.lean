import Upq.InternalExchange

/-! # Opposition on an angular face as a product of the two interval operators -/

noncomputable section
open LinearMap
namespace Upq.Angular.IntervalMap
open Upq.Angular.Order
variable {n a b : ℕ} {S : Sides n a b} {A : Order n} {L : Space a} {N : Space b}
    {U : Space n} {g : L.V →ₗ[ℂ] N.V →ₗ[ℂ] U.V} {p : L.V} {q : N.V}
    (h : IntervalMap S A L N U g) (hu : U.Rational) (hl : L.Rational)
    (hn : N.Rational) (ha : Antitone A.γ)
include h hu hl hn ha

theorem product {w : List (Crossing n)} {l : List (Crossing a)} {r : List (Crossing b)}
    (el : w.filter (Crossing.inside S.left) = l.map (Crossing.through S.left))
    (er : w.filter (Crossing.inside S.right) = r.map (Crossing.through S.right))
    (hp : p ∈ L.weight (S.L A).γ) (hq : q ∈ N.weight (S.R A).γ) :
    A.operator U w (g p q) = g ((S.L A).operator L l p) ((S.R A).operator N r q) := by
  induction w generalizing p q l r with
  | nil =>
    have el' : l = [] := by simpa using el.symm
    have er' : r = [] := by simpa using er.symm
    subst l r
    rfl
  | cons c w ih =>
    obtain ⟨u,v,t⟩ := c
    rw [Order.operator,Module.End.mul_apply]
    dsimp only
    rcases S.cases u with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases S.cases v with ⟨j,rfl⟩|⟨j,rfl⟩
    · obtain ⟨l,rfl,he⟩ := internal_cons (c := ⟨i,j,t⟩) S.left_anti.injective el
      rw [List.filter_cons_of_neg (by simp [Crossing.inside,S.not_right])] at er
      have e := Sides.exchange_left (S := S) (A := A) hu hl (g.flip q)
        (fun i j z ↦ h.left i j z q) (fun z hz ↦ h.weight z hz q hq) hp i j t
      simp only [flip_apply] at e
      rw [e,ih he er (hl.exchange_stable i j t hp) hq]
      rfl
    · rw [List.filter_cons_of_neg (by simp [Crossing.inside,S.not_left])] at el
      rw [List.filter_cons_of_neg (by simp [Crossing.inside,S.not_right])] at er
      have e := Sides.cross_fixed (S := S) hu ha (h.weight p hp q hq) i j (h.cross p hp q hq i j) t
      rw [e.1,ih el er hp hq]
    · rw [List.filter_cons_of_neg (by simp [Crossing.inside,S.not_left])] at el
      rw [List.filter_cons_of_neg (by simp [Crossing.inside,S.not_right])] at er
      have e := Sides.cross_fixed (S := S) hu ha (h.weight p hp q hq) j i (h.cross p hp q hq j i) t
      rw [e.2,ih el er hp hq]
    · obtain ⟨r,rfl,he⟩ := internal_cons (c := ⟨i,j,t⟩) S.right_mono.injective er
      rw [List.filter_cons_of_neg (by simp [Crossing.inside,S.not_left])] at el
      rw [Sides.exchange_right (S := S) (A := A) hu hn (g p) (fun i j z ↦ h.right i j p z) q i j t,
        ih el he hp (hn.exchange_stable i j t hq)]
      rfl

theorem opposition (hp : p ∈ L.weight (S.L A).γ) (hq : q ∈ N.weight (S.R A).γ) :
    A.H U (g p q) = g ((S.L A).H L p) ((S.R A).H N q) :=
  h.product hu hl hn ha (S.L_suborder A).word (S.R_suborder A).word hp hq

end Upq.Angular.IntervalMap
