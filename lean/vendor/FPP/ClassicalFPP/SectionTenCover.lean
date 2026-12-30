import ClassicalFPP.SectionTenInduction
import ClassicalFPP.CentralDescent
import SharedGK.Subquotients.SubquotientCriterion

/-! Descent through a finite central covering in the category of ABPTV. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}

/-- A finite central quotient on the compact factor. The functions on
the quotient are precisely the regular functions invariant under the kernel. -/
structure CentralQuotient (r : J.CompactMap H) : Prop where
  surjective : Function.Surjective r.hom
  tangent : Function.Surjective r.tangent
  finite : Finite r.hom.ker
  central (y : r.hom.ker) (k : L) : y.val * k = k * y.val
  functions (f : J.group.Coord)
    (h : ∀ (x : L) (y : r.hom.ker), J.group.point (x * y.val) f = J.group.point x f) :
    ∃ a, r.coordinate a = f

variable (r : J.CompactMap H)

def TrivialOnKernel (X : GK.{0} J) : Prop :=
  ∀ y : r.hom.ker, ∀ v, X.compactAction y.val v = v

theorem trivial_restrict (X : GK.{0} H) : TrivialOnKernel r (r.restrict.obj X) := by
  intro y v
  change X.compactAction (r.hom y.val) _ = _
  rw [show r.hom y.val = 1 from y.property, map_one]
  rfl

namespace CentralQuotient
variable {r} (q : CentralQuotient r)

include q in
theorem central_action (y : r.hom.ker) : Central J y.val := by
  refine ⟨q.central y, fun x ↦ ?_⟩
  rw [r.adjoint, show r.hom y.val = 1 from y.property, map_one]
  rfl

include q in
theorem descent_compact (X : GK.{0} J) (hx : TrivialOnKernel r X) :
    ∃ ρ : Representation ℂ K X.V, ∀ k : L, ρ (r.hom k) = X.compactAction k := by
  have hk : r.hom.ker ≤ X.compactAction.ker := by
    intro y hy
    exact LinearMap.ext (hx ⟨y,hy⟩)
  obtain ⟨σ, hσ, _⟩ := (centralKernel_descent r.hom.ker X.compactAction).mpr hk
  let e := QuotientGroup.quotientKerEquivOfSurjective r.hom q.surjective
  refine ⟨σ.comp e.symm.toMonoidHom, fun k ↦ ?_⟩
  change σ (e.symm (e (QuotientGroup.mk' r.hom.ker k))) = _
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun hσ k

include q in
theorem descent_joint (X : GK.{0} J) (ρ : Representation ℂ K X.V)
    (hρ : ∀ k : L, ρ (r.hom k) = X.compactAction k) :
    IsGKModule H ρ X.lieAction := by
  have coeff (v : X.V) (f : X.V →ₗ[ℂ] ℂ) (b : J.group.Coord)
      (hb : ∀ k, J.group.point k b = f (X.compactAction k v)) :
      ∃ a, r.coordinate a = b ∧ ∀ k, H.group.point k a = f (ρ k v) := by
    obtain ⟨a,rfl⟩ := q.functions b (by
      intro k y
      rw [hb, hb, ← hρ, ← hρ, map_mul, show r.hom y.val = 1 from y.property, mul_one])
    refine ⟨a,rfl,fun k ↦ ?_⟩
    obtain ⟨j,rfl⟩ := q.surjective k
    rw [hρ, ← r.pullback]
    exact hb j
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    obtain ⟨U,hv,hfin⟩ := X.isGK.1.1 v
    refine ⟨⟨U.toSubmodule, ?_⟩, hv, hfin⟩
    intro k
    obtain ⟨j,rfl⟩ := q.surjective k
    rw [hρ]
    exact U.apply_mem_toSubmodule j
  · intro v f
    obtain ⟨b,hb⟩ := X.isGK.1.2 v f
    obtain ⟨a,_,ha⟩ := coeff v f b hb
    exact ⟨a,ha⟩
  · intro k x v
    obtain ⟨j,rfl⟩ := q.surjective k
    rw [hρ, ← r.adjoint]
    exact X.isGK.2.1 j x v
  intro Y v f
  obtain ⟨T,rfl⟩ := q.tangent Y
  obtain ⟨b,hb,hd⟩ := X.isGK.2.2 T v f
  obtain ⟨a,rfl,ha⟩ := coeff v f b hb
  refine ⟨a,ha,?_⟩
  rw [r.embedding] at hd
  exact (LinearMap.congr_fun (r.differential T) a).symm.trans hd

include q in
theorem descent (X : GK.{0} J) (hx : TrivialOnKernel r X) :
    ∃ Y : GK.{0} H, Nonempty (r.restrict.obj Y ≅ X) := by
  obtain ⟨ρ, hρ⟩ := q.descent_compact X hx
  let Y := ofActions (q.descent_joint X ρ hρ)
  refine ⟨Y, ⟨GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ?_ (fun _ _ ↦ rfl)⟩⟩
  intro k v
  exact LinearMap.congr_fun (hρ k) v

end CentralQuotient
end ClassicalFPP.SectionTen
