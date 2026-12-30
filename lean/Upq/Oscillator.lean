import Upq.ThetaQuotient
import Upq.FockTransport
import Upq.Vacuum

/-! # The Fock spaces and the standard results used for the dual pair

The polynomial space P here includes tensoring with the contragredient
and taking K-invariants. The map π sends a tensor to its class in the
full algebraic theta lift T. The twists are (a+b)/2 and (q-p)/2.
The coordinates on the Cartan subspace range over all Weyl chambers.
The real part of the matrix coefficient is denoted by C. -/

noncomputable section
open ClassicalFPP MeasureTheory
namespace Upq
open PolynomialSpace
variable {D : Datum} {a b : ℤ} {r s : ℕ}

structure Fock (D : Datum) (a b : ℤ) (r s : ℕ) where
  P : Model D r s
  G : UnitaryPair r s
  T : Representations.{0} G.pair
  π : P.V →ₗ[ℂ] T.V
  metric : Sesqui P.V
  C : P.V → P.V → Cartan (min D.p D.q) → ℝ

namespace Fock
variable (F : Fock D a b r s)

/-- The compact Cauchy decomposition in the first possible degree,
with the product metric on compact multiplicities. No coinvariants
or invariant integrals occur in this statement. -/
def Cauchy : Prop := ∀ Q : Shape D.p D.q,
  ∃ e : D.Source a b Q ≃ₗ⋆[ℂ] Harmonic F.P Q,
    ∀ x y, F.metric (e y).val (e x).val = D.limitForm a b Q x y

/-- Loke–Ma, Proposition 2.1 and its proof, (7)–(9).
In the stable range the restriction of each associated holomorphic
module to the smaller Lie algebra is induced from its harmonic space.
In particular the harmonic vectors map onto the full multiplicity.
No condition of unitarity is imposed on the smaller representation. -/
structure StableRange : Prop where
  hc : F.T.IsHarishChandra
  support : ∀ η, F.G.Occurs F.T η → ∃ Q : Shape D.p D.q, η = Q.target r s
  harmonics : ∀ Q : Shape D.p D.q,
    (Harmonic F.P Q).map F.π = F.G.hw F.T (Q.target r s)

/-- Howe's minimal-degree theorem and Przebinda's character correspondence.
See A. Paul, First occurrence for the dual pairs (U(p,q),U(r,s)), §2.
These are statements about simple quotients, independently of any form. -/
structure Duality : Prop where
  minimal : ∀ (Y : F.G.SimpleQuotient F.T) (μ : D.Weight), D.G.Occurs D.X μ →
    (∀ ν : D.Weight, D.G.Occurs D.X ν → degree a b μ.val ≤ degree a b ν.val) →
    F.G.Occurs Y.Y (Shape.ofWeight a b μ |>.target r s)
  character : ∀ (Y : F.G.SimpleQuotient F.T) (Λ : Fin (D.p+D.q) → ℝ),
    D.G.coords.HasMatrixInfinitesimalCharacter D.X Λ →
    F.G.coords.HasMatrixInfinitesimalCharacter Y.Y (thetaParameter D.p D.q r s a b Λ)

/-- The invariant integral pairing in the convergent range, restricted
to algebraic vectors. A fixed positive integrable power of the Cartan
coefficient has been absorbed in ν, and its reciprocal in C. -/
structure Pairing (ν : Measure (Cartan (min D.p D.q))) : Prop where
  continuous : ∀ x y, ContinuousAt (F.C x y) 0
  identity : ∀ x y, F.C x y 0 = (F.metric x y).re
  integrable : ∀ x y, Integrable (F.C x y) ν
  integral : ∃ H : F.G.Form F.T, ∀ x y,
    (H.toForm (F.π x) (F.π y)).re = ∫ t, F.C x y t ∂ν

/-- The matrix coefficient rule for a tensor product with the constant
polynomial of two new columns. The two column factors are independent.
This identity is imposed on the full polynomial space, before evaluation
at any harmonic vector or passage to the quotient. -/
def TensorRule {F' : Fock D a b (r+1) (s+1)} {c : Columns r s}
    (j : F.P.Inclusion F'.P c) : Prop :=
  ∀ x y t, F'.C (j.map x) (j.map y) t =
    (∏ i, (Real.cosh (t i))⁻¹) * (∏ i, (Real.cosh (t i))⁻¹) * F.C x y t

end Fock
end Upq
