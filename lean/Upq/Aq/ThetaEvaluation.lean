import Upq.Aq.GradingConnected
import Upq.Aq.ThetaFunctor

/-! # Evaluation on the two coinduced representations -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
open Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)
  {Z : Representations.{0} Q.leviPair}

abbrev coind (Z : Representations.{0} Q.leviPair) :=
  (normalized Q).normalizedCoinductionFunctor.obj Z

include Q in

theorem connected (e : B) (he : e * e = e) : e = 0 ∨ e = 1 :=
  grading_connected (G := G) D.layout.coordinateBlock Q.restriction
    Q.restriction_surjective Q.restriction_kernel e he

def splitEntry (x : G.g) :=
  (Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * G.coords.lie x *
    (Q.splitBasis : UnitaryMatrixLie p q)

def borelValue (c : Chamber) (x : Q.borel) : ℂ :=
  ∑ i, (D.differential c (Q.order i) : ℂ) * splitEntry Q x.val i i

theorem Principal.evaluation (hz : D.Principal c Q Z) :
    ∃ (W : Representations.{0} Q.borelPair) (f : Z.V →ₗ[ℂ] W.V),
      (∀ (x : Q.borel) v, f (Z.action (LieSubalgebra.inclusion Q.borel_le x) v) =
        borelValue Q c x • f v) ∧
      ∀ (S : Submodule ℂ Z.V), (∀ x v, v ∈ S → Z.action x v ∈ S) →
        (∀ v ∈ S, f v = 0) → S = ⊥ := by
  obtain ⟨W,M,j,hw,hm,hj⟩ := hz
  obtain ⟨a,ha⟩ := hm.separating
  refine ⟨W,a.comp j,?_,?_⟩
  · intro x v
    have e : j (Z.action (LieSubalgebra.inclusion Q.borel_le x) v) =
        M.action (LieSubalgebra.inclusion Q.borel_le x) (j v) := hj.1.1 _ _
    rw [LinearMap.comp_apply,e,ha.1.1,hw.2.1]
    rfl
  intro S hs h
  let T := (show ConnectedPair Q.leviPair from connected Q).stable Z S hs
  have ht := hj.separating Q.splitCompactRestriction ha T (fun v ↦ h _ v.property)
  exact eq_bot_iff.mpr fun v hv ↦ show T.inclusion ⟨v,hv⟩ = 0 by rw [ht]; rfl

theorem project (x : Q.levi) :
    Q.projection (LieSubalgebra.inclusion Q.levi_le x) = x := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (Q.projection (LieSubalgebra.inclusion Q.levi_le x)).val = G.coords.lie x.val
  ext i j
  rw [Q.projection_entries]
  split
  · rfl
  exact ((Q.levi_entries _).mp x.property _ _ ‹_›).symm

def Evaluation (b : (coind Q Z).V →ₗ[ℂ] Z.V) : Prop :=
  ∀ (x : Q.parabolic) v, b ((coind Q Z).action x.val v) =
    Z.action (Q.projection x) (b v) + LinearMap.trace ℂ Q.radical (Q.radicalAction x) • b v

theorem evaluation (Z : Representations.{0} Q.leviPair) :
    ∃ b : (coind Q Z).V →ₗ[ℂ] Z.V, Evaluation Q (Z := Z) b ∧
      ∀ S : Submodule ℂ (coind Q Z).V, (∀ x v, v ∈ S → (coind Q Z).action x v ∈ S) →
        (∀ v ∈ S, b v = 0) → S = ⊥ := by
  obtain ⟨b,hb⟩ := ((stage Q).isCoinduced ((inflater Q).obj Z)).separating
  refine ⟨b,fun x v ↦ (hb.1.1 x v).trans (inflation_action Q Z x (b v)),?_⟩
  intro S hs h
  let T := (show ConnectedPair Q.ambientPair from connected Q).stable (coind Q Z) S hs
  have ht := hb.2 T.asGK T.inclusion T.inclusion_intertwines (fun v ↦ h _ v.property)
  exact eq_bot_iff.mpr fun v hv ↦ show T.inclusion ⟨v,hv⟩ = 0 by rw [ht]; rfl

theorem Evaluation.stable {b : (coind Q Z).V →ₗ[ℂ] Z.V} (hb : Evaluation Q (Z := Z) b)
    {S : Submodule ℂ (coind Q Z).V} (hs : ∀ x v, v ∈ S → (coind Q Z).action x v ∈ S) :
    ∀ x v, v ∈ S.map b → Z.action x v ∈ S.map b := by
  rintro x _ ⟨v,hv,rfl⟩
  let y := LieSubalgebra.inclusion Q.levi_le x
  have h := hb y v
  rw [show Q.projection y = x from project Q x] at h
  rw [eq_sub_of_add_eq h.symm]
  exact (S.map b).sub_mem ⟨_,hs y.val v hv,rfl⟩
    ((S.map b).smul_mem _ ⟨_,hv,rfl⟩)

end Upq.Aq.Vogan.Data
end
