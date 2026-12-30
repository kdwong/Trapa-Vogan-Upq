import Upq.TraceQuotient
import Upq.HighestExchange

/-! # The compact picture on upper invariants

For an intertwiner T, the functional v ↦ ev(Tv) is represented by a
weight vector x. The correspondence T ↦ x is conjugate linear. -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n}

/-- The compact picture of induction from the character γ on the paired
circles, trivial on the residual compact factor. -/
structure Picture (G : UnitaryPair p n) (T : Representations.{0} G.pair) (γ : Angular.Weight n) where
  ev : T.V →ₗ[ℂ] ℂ
  metric : Sesqui T.V
  positive : ∀ v, v ≠ 0 → 0 < (metric v v).re

namespace Picture
variable (C : Picture G T γ) {L : Space n}

def Represents (S : L.V →ₗ[ℂ] T.V) (x : L.V) : Prop :=
  LowerMap L (G.units T) S ∧ x ∈ L.weight γ ∧ ∀ v, C.ev (S v) = ⟪x,v⟫_ℂ

open LinearMap in
theorem Represents.precomp {C : Picture G T γ} {M : Space n} {S : L.V →ₗ[ℂ] T.V} {x}
    (h : C.Represents S x) (hl : L.Rational) (hm : M.Rational) (f : M.V →ₗ[ℂ] L.V)
    (hf : ∀ i j v, L.E i j (f v) = f (M.E i j v)) :
    C.Represents (L := M) (S.comp f) (adjoint f x) := by
  refine ⟨LowerMap.mk (fun i j v ↦ h.1.fixed i j _) ?_,?_,?_⟩
  · intro i j v
    rw [comp_apply,h.1.equiv,hf,comp_apply]
  · intro i
    rw [hm.adjoint_equiv hl hf,h.2.1 i,map_smul]
  · intro v
    rw [comp_apply,h.2.2,adjoint_inner_left]

/-- Compact Frobenius reciprocity together with the restriction of Schur
orthogonality to the inducing character, for probability Haar measure. -/
structure Reciprocity : Prop where
  riesz : ∀ (L : Space n), L.Rational → ∀ S, LowerMap L (G.units T) S →
    ∃ x, C.Represents S x
  lift : ∀ (L : Space n), L.Rational → ∀ x ∈ L.weight γ, ∃ S, C.Represents S x
  pairing : ∀ (L : Space n), L.Rational → ∀ S R x y, C.Represents S x →
    C.Represents R y → tracePair L C.metric S R = ⟪y,x⟫_ℂ
  multiplicity : ∀ (L : Space n) (δ : Angular.Weight n) (h : L.Simple δ),
    G.multiplicity T (dominantLower p h.dominant) = Module.finrank ℂ (L.weight γ)

def Factors (J : Module.End ℂ T.V) (c : Order.Crossing n) : Prop :=
  ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
    C.Represents (J.comp S) (L.exchange γ c.i c.j c.x x)

def Pair (J : Module.End ℂ T.V) : Sesqui T.V := C.metric.compl₂ J

theorem trace_pair (J : Module.End ℂ T.V) (S R : L.V →ₗ[ℂ] T.V) :
    tracePair L (C.Pair J) S R = tracePair L C.metric S (J.comp R) := by
  rw [tracePair_apply,tracePair_apply]
  rfl

end Picture
end Upq
