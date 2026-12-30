import Upq.Connected
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.RelativePairCoefficients
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Pair modules for connected groups from the differential of a rational action -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} {M : GKCoordinates B g}

section
open Representations

/-! ## Projection onto the upper and lower summands of a compact pair -/

structure PairMap (P : GKCoordinates C g) (M : GKCoordinates B g) where
  coordinate : B →ₐc[ℂ] C
  lie : g →ₗ⁅ℂ⁆ g
  compatibility : ∀ D, lie (P.inclusion D) = M.inclusion (coordinateTangentMap coordinate D)

def PairMap.restrict [Rp : P.Presentation] [R : M.Presentation] (a : PairMap P M) (hp : ConnectedPair P) :
    Representations.{0} M ⥤ Representations.{0} P :=
  letI := finiteTangent P
  pairCoordinateTransportFunctor M P a.coordinate a.lie a.compatibility
    (pairCoordinate_adjoint_of_connected M P a.coordinate a.lie Rp.separates hp
      R.adjoint_differential Rp.adjoint_differential a.compatibility) Rp.separates

structure SplitPair (P : GKCoordinates C g) (M : GKCoordinates B g) where
  p : ConnectedPair P
  m : ConnectedPair M
  res : P.CompactRestriction M
  a : PairMap M M
  b : PairMap P M
  add : ∀ x, a.lie x + b.lie x = x
  ab : ∀ x, a.lie (b.lie x) = 0
  ba : ∀ x, b.lie (a.lie x) = 0

namespace SplitPair
variable (S : SplitPair P M)

theorem aa (x : g) : S.a.lie (S.a.lie x) = S.a.lie x := by
  simpa only [S.ba,add_zero] using S.add (S.a.lie x)

theorem bb (x : g) : S.b.lie (S.b.lie x) = S.b.lie x := by
  simpa only [S.ab,zero_add] using S.add (S.b.lie x)

theorem commute (x y : g) : ⁅S.a.lie x,S.b.lie y⁆ = 0 := by
  rw [← S.add ⁅_,_⁆,S.a.lie.map_lie,S.b.lie.map_lie,S.ab,S.ba,lie_zero,zero_lie,zero_add]

variable [R : M.Presentation]

abbrev upperRestriction := S.a.restrict S.m
abbrev top (V : Representations.{0} M) := S.upperRestriction.obj V
abbrev lower [P.Presentation] (V : Representations.{0} M) := (S.b.restrict S.p).obj V
abbrev bot [P.Presentation] (V : Representations.{0} M) : Representations.{0} M := restrictCompact S.res (S.lower V)

theorem top_action (V : Representations.{0} M) (x : g) (v : V.V) :
    (S.top V).action x v = V.action (S.a.lie x) v := rfl

theorem bot_action [P.Presentation] (V : Representations.{0} M) (x : g) (v : V.V) :
    (S.bot V).action x v = V.action (S.b.lie x) v := rfl

def topMap {V W : Representations.{0} M} (f : V.V →ₗ[ℂ] W.V)
    (hf : ∀ x y, f (V.action (S.a.lie x) y) = W.action (S.a.lie x) (f y)) :
    S.top V ⟶ S.top W := ofMap f (S.m.intertwines (Y := S.top V) (Z := S.top W) f hf)

abbrev topHom {V W : Representations.{0} M} (f : V ⟶ W) : S.top V ⟶ S.top W :=
  S.upperRestriction.map f

def lowerAction (I : Representations.{0} M) (x : g) : S.top I ⟶ S.top I :=
  S.topMap (V := I) (W := I) (I.action (S.b.lie x)) (by
    intro y v
    have h := I.action.map_lie (S.a.lie y) (S.b.lie x)
    rw [S.commute,map_zero,LieRing.of_associative_ring_bracket,eq_comm,sub_eq_zero] at h
    exact LinearMap.congr_fun h.symm v)

end SplitPair

/-! ## Rationality detected by a finite family of evaluations -/

namespace ConnectedPair
variable [R : M.Presentation] (h : ConnectedPair M) (Y : Representations.{0} M)
  {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]

open CategoryTheory.Limits

/-- The finite product in the ABPTV category, computed on the underlying vector spaces. -/
abbrev power (ι : Type) [Fintype ι] : Representations.{0} M :=
  ∏ᶜ fun _ : ι ↦ Y

def powerEquiv : (power Y ι).V ≃ₗ[ℂ] (ι → Y.V) :=
  let F := forgetLinear (P := M)
  (IsLimit.conePointUniqueUpToIso
    (isLimitOfHasProductOfPreservesLimit F (fun _ : ι ↦ Y))
    (ModuleCat.HasLimit.productLimitCone (fun _ : ι ↦ F.obj Y)).isLimit).toLinearEquiv

theorem power_action (x : g) (w : (power Y ι).V) (i : ι) :
    powerEquiv Y ((power Y ι).action x w) i = Y.action x (powerEquiv Y w i) :=
  (morphism_intertwines (Pi.π (fun _ : ι ↦ Y) i)).1 x w

include h in
theorem by_evaluation (f : V →ₗ[ℂ] (ι → Y.V)) (hf : Function.Injective f)
    (act : g → V → V) (ha : ∀ x v i, f (act x v) i = Y.action x (f v i)) :
    ∃ T : Representations.{0} M, ∃ E : T.V ≃ₗ[ℂ] V, ∀ x t, E (T.action x t) = act x (E t) := by
  let Z := power Y ι
  let e : Z.V ≃ₗ[ℂ] (ι → Y.V) := powerEquiv Y
  let L := e.symm.toLinearMap.comp f
  have hi := e.symm.injective.comp hf
  have hl (x v) : L (act x v) = Z.action x (L v) := by
    apply e.injective
    funext i
    rw [show e (Z.action x (L v)) i = _ from power_action Y x (L v) i]
    change e (e.symm (f (act x v))) i = Y.action x (e (e.symm (f v)) i)
    rw [e.apply_symm_apply,e.apply_symm_apply,ha]
  let S := h.stable Z (LinearMap.range L) (by
    rintro x _ ⟨v,rfl⟩
    exact ⟨_,hl _ _⟩)
  let E : V ≃ₗ[ℂ] S.asGK.V := LinearEquiv.ofInjective L hi
  refine ⟨S.asGK,E.symm,?_⟩
  intro x t
  obtain ⟨v,rfl⟩ := E.surjective t
  rw [E.symm_apply_apply,E.symm_apply_eq]
  exact Subtype.ext (hl _ _).symm

end ConnectedPair
end

end Upq.Aq

end
