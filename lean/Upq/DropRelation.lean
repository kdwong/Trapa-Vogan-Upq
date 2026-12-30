import Upq.ShiftCrossing
import Upq.MinorPositive

/-! # Comparison of multiplicities before and after changing one endpoint -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A B : Order n} {D R : Rows} {L M : Space n} {j : Fin n}

structure Drop (A B : Order n) (j : Fin n) where
  u : Weight n
  v : Weight n
  σ : Perm (Fin n)
  old : A.Endpoints u v
  new : B.Endpoints u (v-box j)
  first : (A.reorder σ).Starts j
  condition : A.Movable j (v j)
  X : A.SignedMap σ u v
  Y : B.SignedMap σ u (v-box j)

namespace Drop
variable {S : Drop A B j} {x y : L.Bundle} {v w : L.V}

def factor (S : Drop A B j) : ℝ := A.minor (S.v j) j

theorem gamma (S : Drop A B j) : B.γ = A.γ - box j := by
  rw [← S.old.sum,← S.new.sum,add_sub_assoc]

theorem positive (S : Drop A B j) (ha : A.Presents D) (hb : B.Presents R)
    (hp : A.AdjPositive (S.v j)) : 0 < S.factor :=
  S.condition.positive ha (S.gamma ▸ hb.2.1) hp

structure Linked (S : Drop A B j) (L : Space n) (x : L.Bundle) (v : L.V) : Prop where
  source : x ∈ L.defining.weight A.γ
  target : v ∈ L.weight B.γ
  same : S.X.f L.defining (A.adjugate L (S.v j) x) =
    (S.factor:ℂ) • L.insertAt j (S.Y.f L v)

theorem Linked.zero (S : Drop A B j) (L : Space n) : S.Linked L 0 0 :=
  ⟨Submodule.zero_mem _,Submodule.zero_mem _,by simp⟩

theorem Linked.add (hx : S.Linked L x v) (hy : S.Linked L y w) :
    S.Linked L (x+y) (v+w) := by
  refine ⟨Submodule.add_mem _ hx.source hy.source,Submodule.add_mem _ hx.target hy.target,?_⟩
  rw [map_add,map_add,hx.same,hy.same,map_add,map_add,smul_add]

theorem Linked.smul (hx : S.Linked L x v) (c : ℂ) : S.Linked L (c • x) (c • v) := by
  refine ⟨Submodule.smul_mem _ _ hx.source,Submodule.smul_mem _ _ hx.target,?_⟩
  rw [map_smul,map_smul,hx.same,map_smul,map_smul,smul_comm c]

end Drop
end Upq.Angular.Order
