import Upq.GenericCut
import Upq.RegularLines

/-! # Regularity in the second variable and specialization in the first -/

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

theorem regular_argument (u v : Weight n) (a c : ℤ) (w : List (Fin n)) (p : ℕ) (i : Fin n) :
    Scalar (fun q ↦ (passage (u-displace w p q) (v+displace w p q) a c i : ℂ))
      (passage (u-displace w p 0) (v+displace w p 0) a c i) := by
  simp only [passage_displace,Complex.ofReal_add,Complex.ofReal_intCast,displace]
  split
  · exact Scalar.const _
  · push_cast
    exact (Scalar.const _).add Scalar.param

include h
theorem regular_tail (M : Space (n+1)) (F : L.HeadMap M b) (d : ℕ) (x : (L.power d).V) :
    ∀ᶠ p in atTop, Upq.Specialization.Regular
      (fun q ↦ varied A M u v a c w F d p q x) (varied A M u v a c w F d p 0 x) := by
  filter_upwards [h.admissible] with p ht
  have ha : AdmissibleTravel A.γ (a+(c+d))
      (passage (u-displace w p 0) (v+displace w p 0) a (c+d)) := by
    rw [passage_add,← add_assoc]
    exact (ht 0).add d
  have hs := regular_travel (M := M.power d) (s := fun q ↦
    passage (u-displace w p q) (v+displace w p q) a (c+d))
    (regular_argument u v a (c+d) w p) (Upq.Specialization.Regular.const ((F.layer.expand d).f x))
    A.reverse.labels (fun i _ ↦ ha.gap i)
  simp only [varied,cutProjection,comp_apply,prefix_travel,projected,Z_apply,reverse_γ]
  exact (hs.map (M.entry 0)).map _

def specialized (A : Order n) (M : Space (n+1)) (u v : Weight n)
    (a c : ℤ) (w : List (Fin n)) (F : L.HeadMap M b) (d : ℕ) :
    (L.power d).V →ₗ[ℂ] M.V :=
  sample M.V ∘ₗ LinearMap.pi fun p ↦ varied A M u v a c w F d p 0

theorem specialize (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b)
    (hb : b = a+(c+d)) :
    Specializes ((L.power d).weight A.γ) (fun p ↦ varied A M u v a c w F d p 0)
      (specialized A M u v a c w F d) := by
  obtain ⟨N,hN⟩ := h.separated hl hm F hb
  intro x hx
  exact (hN x hx).joint (h.regular_tail M F d x)

end SplitAt
end Order
end Upq.Angular
