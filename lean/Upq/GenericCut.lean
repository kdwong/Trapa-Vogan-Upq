import Upq.LargeDisplacement

/-! # The two identities before specialization at a singular cut -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
open Space
variable {l : List (Fin n)}
namespace SplitAt
variable (h : A.SplitAt u v a c w l)

theorem cancellation (hm : M.Rational) (η u v : Weight n) (a c : ℤ) (w : List (Fin n)) :
    ∀ᶠ p : ℕ in atTop, ∀ q, Cancels M η (a+c)
      (passage (u-displace w p q) (v+displace w p q) a c) w := by
  have h₁ (i : Fin n) : Tendsto (fun p : ℕ ↦ passage u v a c i + (p:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (z-passage u v a c i))] with p hp
    change z - _ ≤ (p:ℝ) at hp
    linarith
  have h₂ (i : Fin n) := (h₁ i).eventually (large_exchange hm (frontWeight η (a+c))
    (Fin.succ_ne_zero i).symm)
  filter_upwards [eventually_all.mpr h₂] with p hp q i hi
  rw [passage_displace,displace,if_pos hi,Int.cast_natCast]
  exact hp i

def varied (A : Order n) (M : Space (n+1)) (u v : Weight n) (a c : ℤ) (w : List (Fin n))
    (F : L.HeadMap M b) (d p q : ℕ) :=
  A.cutProjection M (u-displace w p q) (v+displace w p q) a c w F d

variable (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b)
    (hb : b = a+(c+d))
include h hl hm hb

theorem second_product {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) :
    ∀ᶠ p : ℕ in atTop, ∀ q,
      varied A M u v a c w F d p q (A.falling L (v+displace w p q) (c+1) d x) =
      M.travel A.γ (a+c) (fun i ↦ passage u v a c i + q) l.reverse (F.layer.φ hm d x) := by
  filter_upwards [h.admissible,cancellation hm A.γ u v a c w] with p ht he q
  rw [varied,cut_lower hm (sum_displace h.sum _) (ht q) hl F hb hx h.labels (he q),
    tail_travel _ _ _ _ _ _ _ h.labels]

theorem separated : ∃ N, Swept N ((L.power d).weight A.γ) (varied A M u v a c w F d) := by
  obtain ⟨N,hN⟩ := h.diagonal d
  refine ⟨N,A.separate_lines hl hN ?_⟩
  intro x hx
  let f (q : ℕ) := M.travel A.γ (a+c) (fun i ↦ passage u v a c i + q) l.reverse (F.layer.φ hm d x)
  refine (Separate.fixed f N).congr ?_
  filter_upwards [h.second_product hl hm F hb hx] with p hp q _
  exact (hp q).symm

end SplitAt
end Order
end Upq.Angular
