import Upq.MarkedTriangles
import Upq.FirstPosition
import Upq.StableRadical
import Upq.OppositionAdjoint

/-! # Passage to the simple subquotient after inserting a row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem old_radical (ha : A.Presents D) (hm : M.Rational)
    {v : M.Bundle} (hv : v ∈ M.defining.weight (A.adjoinAt x j 0).γ)
    (h₀ : A.H (M.defining.omitAt j) v = 0) (z : ℝ) :
    A.H (M.defining.omitAt j) ((A.adjoinAt x j 0).P M z v) = 0 := by
  rw [Space.old_zero A j hm] at h₀ ⊢
  obtain ⟨he,hf⟩ := A.marked_matrix M x j z v
  rw [he,hf,map_smul,map_sub,map_sub,Space.old_expansion A j hm,
    map_smul,Space.old_contraction A j hm,h₀.1,h₀.2,
    polynomial_radical ha (hm.omitAt j) (Space.omit_defining hv).2 h₀.2]
  simp [Space.old_contraction A j hm,h₀.1,h₀.2]

variable (X : RadialMap (A.adjoinAt x j k) (A.adjoinAt x j 0))

def inducedFamily (ha : A.Presents D) : StableFamily (A.adjoinAt x j k) where
  vanishes U u := A.H (U.omitAt j) (X.f U u) = 0
  natural := by
    intro U V hu hv g hg u _ he
    rw [X.natural hu hv g hg,Space.opposition_map (hu.omitAt j) (hv.omitAt j) g
      (fun _ _ ↦ hg _ _) A,he,map_zero]
  lowest := by
    intro U hu u hw he
    have hw' := Space.omit_weight hw
    have hk (a b : Fin n) (h : a < b) : (U.omitAt j).E a b u = 0 :=
      hu.kill_highest hw _ _ (Fin.succAbove_lt_succAbove_iff.mpr h)
    rwa [X.lowest hu u hw,fixes_highest ha (hu.rational.omitAt j) hw' hk] at he
  auxiliary := by
    intro U hu v hw he
    rw [X.polynomial hu v hw]
    exact old_radical ha hu (X.weight hu.defining _ hw) he _

include X in
theorem induced_radical (ha : A.Presents D) (hb : (A.adjoinAt x j k).Presents (x ::ₘ D))
    (hm : M.Rational) {v : M.V} (hv : v ∈ M.weight (A.adjoinAt x j k).γ)
    (h₀ : A.H (M.omitAt j) (X.f M v) = 0) :
    (A.adjoinAt x j k).H M v = 0 :=
  (inducedFamily X ha).radical hb hm hv h₀

end Order
end Upq.Angular
