import Upq.OscillatorFixed

/-! # Polynomial invariants, evaluation and the integral on the quotient -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}

open PolynomialSpace

namespace Stage
variable (F : Stage S r s)

abbrev m := (F.E.matrix 1 |>.comp F.ι).compl₂ F.ι

def fock (a b : ℤ) : Fock D a b r s where
  P := F.W
  G := F.J.G
  T := F.J.lift
  π := F.J.map.comp F.ι
  metric := F.m
  C := fun x y t ↦ (F.E.matrix (P.a t) (F.ι x) (F.ι y)).re

theorem evaluates (a b : ℤ) (η : Dominant r s) :
    ∀ x ∈ F.W.initial η, (F.fock a b).π x ∈ F.J.G.hw F.J.lift η := by
  have he : Compact.Intertwines F.W.E (F.J.G.units F.J.lift) (F.fock a b).π := by
    rintro ⟨⟨i,j⟩,h⟩ v
    change F.J.map (F.ι (F.W.E i j v)) = F.J.G.units F.J.lift i j (F.J.map (F.ι v))
    rw [← F.J.equivariant]
    exact congrArg F.J.map (F.compact ⟨(i,j),h⟩ v)
  exact fun _ hx ↦ he.map_highest hx.2

theorem spherical (k l : Rotation D.p D.q) (g : RealGroup D.p D.q) (x y : F.W.V) :
    F.E.matrix (k.val * g * l.val) (F.ι x) (F.ι y) = F.E.matrix g (F.ι x) (F.ι y) := by
  have hk : k.val⁻¹ ∈ {u : RealGroup D.p D.q | star (matrix u) * matrix u = 1} := by
    have he : k.val.val ∈ SectionSix.starFormPreservingUnits (1 : UnitaryMatrixLie D.p D.q) := by
      change star (matrix k.val) * 1 * matrix k.val = 1
      rw [mul_one,k.property]
    have hh := (SectionSix.starFormPreservingUnits _).inv_mem he
    change star (matrix k.val⁻¹) * 1 * matrix k.val⁻¹ = 1 at hh
    rwa [mul_one] at hh
  rw [F.fixed]
  apply (starRingEnd ℂ).injective
  rw [F.E.conjugate,F.E.conjugate,mul_inv_rev,F.fixed ⟨k.val⁻¹,hk⟩]

variable (hb : F.E.Bounded) (hn : S.exponent + 2*((D.p:ℝ)+D.q-1) < (r:ℝ)+s)
def form : F.J.G.Form F.J.B :=
  Aq.ConnectedPair.form (Aq.CompactProduct.connectedPair F.J.G) F.J.G.context.conjugation F.J.B
    (F.E.integral hb hn) (F.E.hermitian hb hn) (fun Z x y ↦ by
      simp only [Tensor.integral_apply,F.invariant])

include hb hn in
theorem tensorPairing (a b : ℤ) :
    (F.fock a b).TensorPairing (Polar.cartanMeasure D.p D.q) := by
  refine ⟨?_,?_,?_,F.J.B,F.J.projection,F.ι,F.J.ρ,F.form hb hn,F.J.onto,fun _ ↦ rfl,
    F.J.kernel.le,F.E.annihilates hb hn F.differential,?_⟩
  · intro x y
    exact (Complex.continuous_re.comp ((F.E.continuous_matrix (F.ι x) (F.ι y)).comp P.continuous)).continuousAt
  · intro x y
    change (F.E.matrix (P.a 0) (F.ι x) (F.ι y)).re = _
    rw [P.zero]
    rfl
  · intro x y
    exact (P.radial_integral (F.E.integrable hb hn (F.ι x) (F.ι y))
      (fun k l t ↦ F.spherical k l (P.a t) x y)).1
  intro x y
  exact (P.radial_integral (F.E.integrable hb hn (F.ι x) (F.ι y))
    (fun k l t ↦ F.spherical k l (P.a t) x y)).2

end Stage
end Upq.Oscillator
end
