import Upq.Aq.Changes
import Upq.Aq.Simple
import Upq.StableSpan
import Upq.QuadraticAdjoint

/-! # A compact multiplicity description of the coefficient action

The equations are written on finite compact test modules. The
intertwiner corresponding to a weight vector is allowed to vanish. -/

noncomputable section
open ClassicalFPP LinearMap
open scoped InnerProductSpace
namespace Upq.Aq
open Angular
variable {q : ℕ}

namespace Coeff
variable (C : Coeff q)

def adjust (r : ℤ) : Coeff q where
  V := C.V
  D i j := C.D i j - (if i = j then (r:ℂ) else 0) • (1 : Module.End ℂ C.V)
  P z := C.P (z+(r:ℝ)/2)

def adjustment (r : ℤ) : C.Change (C.adjust r) (-((r:ℝ)/2)) where
  e := LinearEquiv.refl _ _
  lower := by
    intro i j x
    change C.D i j x - (if i = j then (r:ℂ) else 0) • x =
      C.D i j x + (if i = j then 2 * ((-((r:ℝ)/2):ℝ):ℂ) else 0) • x
    split <;> push_cast <;> module
  poly := by
    intro z i j x
    change C.P (z + -((r:ℝ)/2) + (r:ℝ)/2) i j x = _
    rw [neg_add_cancel_right]
    rfl

structure Adjoint (H : Sesqui C.V) : Prop where
  lower : ∀ i j x y, H (C.D i j x) y = H x (C.D j i y)
  poly : ∀ z i j x y, H (C.P z i j x) y = H x (C.P z j i y)

def Positive (H : Sesqui C.V) : Prop := ∀ x ≠ 0, 0 < (H x x).re

def auxiliary (L : Space q) (z : ℝ) (S : L.Bundle →ₗ[ℂ] C.V) : L.Bundle →ₗ[ℂ] C.V :=
  L.combine (Column.act (C.P z) 0 (L.columns S))

theorem auxiliary_apply (L : Space q) (z : ℝ) (S : L.Bundle →ₗ[ℂ] C.V) (i : Fin q) (v : L.V) :
    C.auxiliary L z S (L.insertAt i v) = ∑ j, C.P z i j (S (L.insertAt j v)) := by
  rw [auxiliary,Space.combine_insert,Column.act_apply,zero_smul,zero_add]
  rfl

end Coeff

/-- A family of maps on compact test modules intertwining the lower
action and the quadratic polynomial. -/
structure Correspondence (A : Order q) (C : Coeff q) where
  H : Sesqui C.V
  adj : C.Adjoint H
  simple : C.Simple
  represents : ∀ L : Space q, (L.V →ₗ[ℂ] C.V) → L.V → Prop
  realize : ∀ L : Space q, L.Rational → ∀ x ∈ L.weight A.γ, ∃ S, represents L S x
  weight : ∀ {L S x}, represents L S x → x ∈ L.weight A.γ
  lower : ∀ {L S x}, represents L S x → S ∈ L.intertwiners C.D
  natural : ∀ {L M : Space q}, L.Rational → M.Rational →
    ∀ (S : L.V →ₗ[ℂ] C.V) x, represents L S x →
    ∀ (f : M.V →ₗ[ℂ] L.V), f ∈ M.intertwiners L.E →
      represents M (S.comp f) (adjoint f x)
  trace : ∀ {L : Space q}, L.Rational → ∀ {S T x y}, represents L S x → represents L T y →
    tracePair L H S T = ⟪A.H L y,x⟫_ℂ
  poly : ∀ {L : Space q}, L.Rational → ∀ {S x}, represents L.defining S x →
    ∀ z : ℝ, represents L.defining (C.auxiliary L z S) (A.P L z x)

def pull {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (H : Sesqui V) (f : U →ₗ[ℂ] V) : Sesqui U :=
  (H.comp f).compl₂ f

section
variable {p : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)

abbrev incl (r : ℤ) : ((W G X).adjust r).V →ₗ[ℂ] X.V := (G.upperInvariants X).subtype

theorem adjoint_restriction (r : ℤ) (H : G.Form X) :
    ((W G X).adjust r).Adjoint (pull H.toForm (incl G X r)) := by
  constructor
  · intro i j x y
    change H.toForm (G.units X (.inr i) (.inr j) x.val -
      (if i = j then (r:ℂ) else 0) • x.val) y.val =
        H.toForm x.val (G.units X (.inr j) (.inr i) y.val -
          (if j = i then (r:ℂ) else 0) • y.val)
    have ha := G.units_adjoint X H (.inr i) (.inr j) x.val y.val
    by_cases h : i = j
    · subst j
      simpa [sign] using ha
    · simpa [h,Ne.symm h,sign] using ha
  · intro z i j x y
    exact quad_adjoint (G.units_adjoint X H) _ _ _ x.val y.val

theorem positive_restriction (r : ℤ) (H : G.Form X)
    (h : ∀ x ≠ 0, 0 < (H.toForm x x).re) :
    ((W G X).adjust r).Positive (pull H.toForm (incl G X r)) :=
  fun x hx ↦ h x.val (fun he ↦ hx (Subtype.ext he))

end
end Upq.Aq
