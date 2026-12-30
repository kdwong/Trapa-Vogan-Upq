import Upq.Aq.Infinitesimal

/-! # The compact Levi algebra is tested by the three blocks of matrix units -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open CategoryTheory
namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {s : Middle e hn hm P.layout} (r : Sorting s)
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}
namespace Sorting
local notation "𝔨" => Rows.compactLie H
local notation "𝔩" => P.compactLevi
local notation "𝕋" => (𝔨) ⧸ P.compactLevi.toSubmodule
local notation "𝓘" => Fin (p+2*m+q)
local notation "𝓝" => Node p m

section
open Invariant
variable (V : Representations.{0} P.N.ambientPair) {j : ℕ}

def wedgeAction (j : ℕ) : (𝔨) →ₗ[ℂ] Module.End ℂ (Exterior p m j) :=
  (exteriorActionLieHom j).toLinearMap.comp (tangentMap.comp r.mat)

theorem unit_test (f : Cochains r V j) (i k : 𝓝) (h : height i = height k)
    (w : Exterior p m j) :
    V.action (generator H (r.order i) (r.order k)).val (f.val w) =
      f.val (exteriorAction (action (r.mat (generator H (r.order i) (r.order k)))) j w) := by
  rw [r.mat_unit]
  rcases i with i | (i | i) <;> rcases k with k | (k | k) <;> simp [height] at h
  · exact (f.property (.left i k) w).symm
  · exact (f.property (.mid i k) w).symm
  · exact (f.property (.right i k) w).symm

theorem all_tests (f : Cochains r V j) (x : 𝔩) (w : Exterior p m j) :
    V.action (r.factor.S.a.lie x.val).val (f.val w) =
      f.val (r.wedgeAction j (r.factor.S.a.lie x.val) w) := by
  let ρ := V.action.toLinearMap.comp (𝔨).incl.toLinearMap
  let T := (ρ.flip (f.val w)).eqLocus (f.val.comp ((r.wedgeAction j).flip w))
  change RowProjection.lie true H x.val ∈ T
  rw [RowProjection.formula]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro k _
  obtain ⟨i,rfl⟩ := r.order.surjective i
  obtain ⟨k,rfl⟩ := r.order.surjective k
  by_cases h : height i = height k
  · exact Submodule.smul_mem T _ (r.unit_test V f i k h w)
  have hz : H.coords.lie x.val.val (first q (r.order i)) (first q (r.order k)) = 0 :=
    r.blocks x i k h
  rw [hz,zero_smul]
  exact Submodule.zero_mem _

theorem criterion (f : Exterior p m j →ₗ[ℂ] V.V) :
    f ∈ cochains r V j ↔ ∀ (x : 𝔩) w,
      V.action (r.factor.S.a.lie x.val).val (f w) =
        f (exteriorAction (action (r.mat x.val)) j w) := by
  constructor
  · intro hf x w
    have he := r.all_tests V (j := j) ⟨f,hf⟩ x w
    change V.action _ (f w) =
      f (exteriorAction (action (r.mat (r.factor.S.a.lie x.val))) j w) at he
    rw [r.top_mat] at he
    exact he
  intro h a w
  obtain ⟨x,hx,hm⟩ := r.realize a
  have he := h x w
  rw [hx,hm] at he
  exact he.symm
end

section
/-! ## Explicit relative cochains and the projective resolution -/

variable (V : Representations.{0} P.N.ambientPair) (j : ℕ)

open Representations

set_option maxHeartbeats 800000 in
def cochainIso : r.factor.Hom V j ≃ₗ[ℂ] Cochains r V j := by
  refine (r.factor.onGenerators V j).trans
    { toFun := fun F ↦ ⟨(linearMap F).comp (r.exterior j).symm.toLinearMap, ?_⟩
      invFun := fun f ↦ ofMap (f.val.comp (r.exterior j).toLinearMap) ?_
      left_inv := fun F ↦ hom_ext (LinearMap.ext fun v ↦ ?_)
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun w ↦ ?_)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · apply (r.criterion V _).mpr
    intro x w
    let e := r.exterior j
    refine ((morphism_intertwines F).1 x (e.symm w)).symm.trans (congrArg (linearMap F) ?_)
    exact e.eq_symm_apply.mpr ((r.exterior_action x j _).trans
      (congrArg (exteriorAction (action (r.mat x.val)) j) (e.apply_symm_apply w)))
  · apply (show ConnectedPair P.compactLeviPair from P.realized.connected).intertwines
    intro x v
    exact (congrArg f.val (r.exterior_action x j v)).trans
      ((r.criterion V _).mp f.property x (r.exterior j v)).symm
  · exact congrArg (linearMap F) ((r.exterior j).symm_apply_apply v)
  · exact congrArg f.val ((r.exterior j).apply_symm_apply w)

theorem cochain_action (F : r.factor.Hom V j) {u : UEA (p+2*m) q} (hu : Commutes u) (v) :
    (r.cochainIso V j (F ≫ r.factor.action V hu)).val v =
      UpperFactor.matrix V u ((r.cochainIso V j F).val v) :=
  rfl
end

end Sorting
end Relative
end Upq.Aq

end
