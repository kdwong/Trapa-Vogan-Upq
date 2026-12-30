import ClassicalFPP.PairCharacterTwist
import ClassicalFPP.WeaklyGoodRealization
import Mathlib.RingTheory.HopfAlgebra.GroupLike

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R₀ : P.Presentation]

/-- Twisting by a one-dimensional algebraic pair character preserves irreducibility. -/
theorem isIrreducible_twistCharacter (Z : Representations.{u} P) (hZ : Z.IsIrreducible)
    (c : GroupLike ℂ B) (a : g →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (t : g →ₗ[ℂ] ℂ)
    (ha : ∀ x v, a x v = Z.action x v + t x • v)
    (ht : ∀ x, t.rTensor B (P.adjoint.coact x) = t x ⊗ₜ[ℂ] (1 : B))
    (hd : ∀ D, t (P.inclusion D) = tangentFunctional B D (c : B)) :
    (Z.twistCharacter c a t ha ht hd).IsIrreducible := by
  let X := Z.twistCharacter c a t ha ht hd
  let cX : TauCeti.Comodule ℂ B Z.V := X.coaction
  letI := cX
  change Nontrivial Z.V ∧ ∀ S : TauCeti.Subcomodule ℂ B Z.V,
    (∀ x v, v ∈ S → X.action x v ∈ S) → S = ⊥ ∨ S = ⊤
  refine ⟨hZ.1, ?_⟩
  intro S hS
  let inv := antipode ℂ (c : B)
  let W : Submodule ℂ Z.V := S.carrier
  have hW (x : g) (v : Z.V) (hv : v ∈ W) : a x v ∈ W := hS x v hv
  let i := TensorProduct.map W.subtype (LinearMap.id : B →ₗ[ℂ] B)
  have hcomp : (RationalComodule.shift Z.V inv).comp i =
      i.comp (RationalComodule.shift W inv) := by
    apply TensorProduct.ext'
    intro v b
    rfl
  have hcancel : (RationalComodule.shift Z.V inv).comp (RationalComodule.shift Z.V (c : B)) =
      LinearMap.id := by
    apply TensorProduct.ext'
    intro v b
    change v ⊗ₜ[ℂ] ((b * (c : B)) * inv) = v ⊗ₜ[ℂ] b
    rw [mul_assoc, c.isGroupLikeElem_val.mul_antipode_cancel, mul_one]
  have hcoact (v : Z.V) (hv : v ∈ W) :
      Z.coact v ∈ LinearMap.range i := by
    obtain ⟨w, hw⟩ := S.coact_mem' hv
    change i w = X.coact v at hw
    have e : cX = (letI := Z.coaction; RationalComodule.twist c) :=
      R₀.action_injective X.action_coaction
    unfold Representations.coact at hw
    change i w = cX.coact v at hw
    rw [e] at hw
    change i w = RationalComodule.shift Z.V (c : B) (Z.coact v) at hw
    refine ⟨RationalComodule.shift W inv w, ?_⟩
    change (i.comp (RationalComodule.shift W inv)) w = Z.coact v
    rw [← hcomp, LinearMap.comp_apply, hw, ← LinearMap.comp_apply, hcancel, LinearMap.id_apply]
  have hcar : W = ⊥ ∨ W = ⊤ := by
    letI := Z.coaction
    let R : TauCeti.Subcomodule ℂ B Z.V := TauCeti.Subcomodule.ofSubmodule W hcoact
    have hstable (x : g) (v : Z.V) (hv : v ∈ R) : Z.action x v ∈ R := by
      change v ∈ W at hv
      change Z.action x v ∈ W
      have hs := W.sub_mem (hW x v hv) (W.smul_mem (t x) hv)
      simpa only [ha, add_sub_cancel_right] using hs
    change R.toSubmodule = ⊥ ∨ R.toSubmodule = ⊤
    rcases hZ.2 R hstable with hb | ht'
    · exact Or.inl (by rw [hb, TauCeti.Subcomodule.bot_toSubmodule])
    · exact Or.inr (by rw [ht', TauCeti.Subcomodule.top_toSubmodule])
  exact hcar.imp TauCeti.Subcomodule.toSubmodule_eq_bot.mp
    TauCeti.Subcomodule.toSubmodule_eq_top.mp

end ClassicalFPP.Representations
