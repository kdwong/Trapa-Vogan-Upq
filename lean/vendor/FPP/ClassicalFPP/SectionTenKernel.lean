import SharedGK.Modules.Basic
import ClassicalFPP.SectionTenCenter
import SharedGK.DerivedFunctors.RightDerived

/-! The action of a central compact element through the two adjunctions. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.RealCoveringGroups.HarishChandraPair
namespace ClassicalFPP.SectionTen

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}

/-- A central element of the compact factor acting trivially in the adjoint representation. -/
structure Central (H : HarishChandraPair K g) (z : K) : Prop where
  commute (k : K) : z * k = k * z
  trivial (x : g) : H.adjoint z x = x

namespace Central
variable {z : K} (c : Central H z)

/-- The corresponding natural endomorphism on the whole algebraic category. -/
def action (c : Central H z) : 𝟭 (GK.{0} H) ⟶ 𝟭 (GK.{0} H) where
  app X := GK.ofLinear (X.compactAction z)
    (fun k v ↦ by
      change X.compactAction z (X.compactAction k v) = X.compactAction k (X.compactAction z v)
      exact DFunLike.congr_fun ((map_mul X.compactAction z k).symm.trans
        ((congrArg X.compactAction (c.commute k)).trans (map_mul X.compactAction k z))) v)
    (fun x v ↦ by
      change X.compactAction z (X.lieAction x v) = X.lieAction x (X.compactAction z v)
      rw [X.isGK.2.1, c.trivial x])
  naturality X Y f := GK.hom_ext (LinearMap.ext fun v ↦ (GK.group f z v).symm)

theorem action_eq_id (X : GK.{0} H) :
    c.action.app X = 𝟙 X ↔ ∀ v, X.compactAction z v = v := by
  refine ⟨fun h v ↦ LinearMap.congr_fun (congrArg GK.linear h) v, ?_⟩
  intro h
  exact GK.hom_ext (LinearMap.ext h)

variable {U : LieSubalgebra ℂ g} (h : H.Stable U)

include c in
theorem on_subalgebra : Central h.pair z :=
  ⟨c.commute, fun x ↦ Subtype.ext (c.trivial x.val)⟩

theorem coinduction (X : GK.{0} h.pair) :
    h.coinduce.map ((c.on_subalgebra h).action.app X) = c.action.app (h.coinduce.obj X) :=
  central_right_adjoint h.coinductionAdjunction c.action (c.on_subalgebra h).action
    (fun _ ↦ GK.hom_ext rfl) X

variable (r : J.CompactMap H) {y : L} (b : Central J y)

theorem zuckerman (e : r.hom y = z) (X : GK.{0} J) :
    r.zuckerman.map (b.action.app X) = c.action.app (r.zuckerman.obj X) := by
  apply central_right_adjoint r.zuckermanAdjunction c.action b.action _ X
  intro Y
  apply GK.hom_ext
  apply LinearMap.ext
  intro v
  change Y.compactAction z v = Y.compactAction (r.hom y) v
  rw [e]

theorem derived (e : r.hom y = z) (n : ℕ) (X : GK.{0} J) :
    (r.rightZuckerman n).map (b.action.app X) = c.action.app ((r.rightZuckerman n).obj X) :=
  central_right_derived r.zuckerman b.action c.action (c.zuckerman r b e) n X

end Central
end ClassicalFPP.SectionTen
