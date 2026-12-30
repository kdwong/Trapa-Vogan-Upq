import Upq.ProjectedUpper
import Upq.LineParameters
import Upq.ExpandSymmetry
import Upq.Lemma74

/-! # The two projected formulas in increasing order of parameters -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

theorem projected_reverse (hm : M.Rational) (F : L.LayerMap M b)
    (A B : Order n) (u v w : Weight n) (a c : ℤ) (z : ℝ)
    {x : (L.power d).V} (hs : L.Signed (d := d) 1 x) :
    A.projected M u v a c d ((F.expand d).f (B.rising L w z d x)) =
      A.projected M u v a c d ((F.expand d).f (B.falling L w z d x)) := by
  cases d with
  | zero => rfl
  | succ d =>
    let f := A.projected M u v a c (d+1) ∘ₗ (F.expand (d+1)).f
    have hf (i j : Fin (d+1)) y : f (L.shuffle (swap i j) y) = f y := by
      simp only [f,comp_apply,F.expand_shuffle,projected,Z_shuffle _ _ _ _ hm]
    exact (B.lines_permute L w f hf
      (fun i j hij ↦ by simpa using hs i j hij) (fun i ↦ z+i.val) Fin.revPerm).symm

variable (hm : M.Rational) (hg : u+v = A.γ)
    (ht : AdmissibleTravel A.γ (a+c) (passage u v a c))
include hm hg ht

variable (hl : L.Rational) (F : L.HeadMap M b) (hb : b = a+(c+d))
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) (hs : L.Signed (d := d) 1 x)
include hl hb hx hs


theorem projected_U :
    A.projected M u v a (c+d) d ((F.layer.expand d).f (A.rising L u (a+1) d x)) =
      (-1:ℂ)^d • F.layer.φ hm d x := by
  rw [projected_reverse hm F.layer A A _ _ _ _ _ _ hs]
  exact projected_lower hm hg (by rw [passage_add,← add_assoc]; exact ht.add d) hl F hb hx

theorem projected_V :
    A.projected M u v a (c+d) d
      ((F.layer.expand d).f (A.reverse.rising L v (c+1) d x)) =
    M.travel A.γ (a+c) (passage u v a c) A.labels (F.layer.φ hm d x) := by
  rw [projected_reverse hm F.layer A A.reverse _ _ _ _ _ _ hs]
  exact projected_higher hm hg ht hl F.layer hb hx

end Order
end Upq.Angular
