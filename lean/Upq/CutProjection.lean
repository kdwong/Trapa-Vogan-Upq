import Upq.LargeInverse
import Upq.SweepExcursion

/-! # Projection to the marked position after a reversed passage -/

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

def cutProjection (A : Order n) (M : Space (n+1)) (u v : Weight n)
    (a c : ℤ) (w : List (Fin n)) (F : L.HeadMap M b) (d : ℕ) :
    (L.power d).V →ₗ[ℂ] M.V :=
  M.travel A.γ (a+c) (-(passage u v a c)) w ∘ₗ
    A.reverse.projected M u v a (c+d) d ∘ₗ (F.layer.expand d).f

def Cancels (M : Space (n+1)) (η : Weight n) (b : ℤ)
    (t : Fin n → ℝ) (w : List (Fin n)) :=
  ∀ i ∈ w, ∀ x ∈ M.weight (frontWeight η b),
      M.exchange (frontWeight η b) 0 i.succ (-t i)
        (M.exchange (frontWeight η b) 0 i.succ (t i) x) = x

variable (hm : M.Rational) (hg : u+v = A.γ)
    (ht : AdmissibleTravel A.γ (a+c) (passage u v a c))
    (hl : L.Rational) (F : L.HeadMap M b) (hb : b = a+(c+d))
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
include hm hg ht hl hb hx

theorem cut_upper (w : List (Fin n)) (hs : L.Signed (d := d) 1 x) :
    A.cutProjection M u v a c w F d (A.reverse.rising L u (a+1) d x) =
      (-1:ℂ)^d • M.travel A.γ (a+c) (-passage u v a c) w (F.layer.φ hm d x) := by
  rw [cutProjection,comp_apply,comp_apply,projected_U (A := A.reverse) hm hg ht hl F hb hx hs,
    map_smul]

theorem cut_lower (hw : A.labels = w ++ l) (he : Cancels M A.γ (a+c) (passage u v a c) w) :
    A.cutProjection M u v a c w F d (A.falling L v (c+1) d x) =
    M.travel A.γ (a+c) (passage u v a c) l.reverse (F.layer.φ hm d x) := by
  have hh := projected_higher (A := A.reverse) hm hg ht hl F.layer hb hx
  rw [reverse_reverse,labels_reverse,hw,List.reverse_append,travel_append,
    Module.End.mul_apply,reverse_γ] at hh
  rw [cutProjection,comp_apply,comp_apply,hh]
  have hy := F.layer.φ_weight hm hx
  rw [show b-d = a+c by omega] at hy
  exact travel_cancel hm he (travel_weight hm _ _ hy)

theorem cut_lower_sym (hw : A.labels = w ++ l) (he : Cancels M A.γ (a+c) (passage u v a c) w)
    (hs : L.Signed (d := d) 1 x) :
    A.cutProjection M u v a c w F d (A.rising L v (c+1) d x) =
    M.travel A.γ (a+c) (passage u v a c) l.reverse (F.layer.φ hm d x) := by
  rw [← cut_lower hm hg ht hl F hb hx hw he]
  simp only [cutProjection,comp_apply,projected_reverse hm F.layer A.reverse A _ _ _ _ _ _ hs]

end Order
end Upq.Angular
