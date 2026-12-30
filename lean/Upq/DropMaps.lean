import Upq.DropRelation

/-! # The comparison relation is preserved by compact maps and polynomial entries -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A B : Order n} {D R : Rows} {L M : Space n} {j : Fin n}
namespace Drop
variable {S : Drop A B j} {x y : L.Bundle} {v w : L.V}

theorem tensor_insert (f : L.V →ₗ[ℂ] M.V) (j : Fin n) (v : L.V) :
    L.tensorMap M f (L.insertAt j v) = M.insertAt j (f v) := by
  apply M.bundle_ext
  intro i
  rw [tensor_component,insert_apply,insert_apply,apply_ite f,map_zero]

theorem Linked.map (hx : S.Linked L x v) (hl : L.Rational) (hm : M.Rational)
    (f : L.V →ₗ[ℂ] M.V) (hf : ∀ i j v, M.E i j (f v) = f (L.E i j v)) :
    S.Linked M (L.tensorMap M f x) (f v) := by
  refine ⟨map_weight _ (tensor_equiv f hf) hx.source,map_weight f hf hx.target,?_⟩
  rw [tensor_adjugate _ _ _ _ hf,S.X.natural hl.defining hm.defining _ (tensor_equiv f hf),
    hx.same,map_smul,tensor_insert,S.Y.natural hl hm f hf]

theorem Linked.step (ha : A.Presents D) (hl : L.Rational)
    {p : L.defining.Bundle} (h : S.Linked L.defining p x) (z : ℝ) :
    S.Linked L.defining (A.liftStep L (S.v j) z p) (((z:ℂ) - S.v j) • B.P L z x) := by
  refine ⟨A.liftStep_weight hl h.source _ _,
    Submodule.smul_mem _ _ (B.P_weight hl z h.target),?_⟩
  rw [S.X.after_lift ha hl h.source,h.same,map_smul,map_smul,map_smul,map_smul,
    S.first.crossing,same_oriented A B,map_smul,S.Y.polynomial hl x h.target,map_smul]

end Drop
end Upq.Angular.Order
