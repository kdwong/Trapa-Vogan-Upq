import SharedGK.Modules.Basic
import ClassicalFPP.UnitaryBlockCharacters
import ClassicalFPP.SeparatingPointRestriction

/-! # First signatures for U(p,q)

The compact algebraic group and Lie algebra form an ABPTV Harish–Chandra pair.
The coaction in its FPP coordinates records the rational action of the entire group.
All compact forms below are restrictions to full isotypic components.
The variable X is independent of any parametrization by inducing data. -/

noncomputable section
open Langlands.RealCoveringGroups

open ClassicalFPP ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace Upq

/-- Algebraic coordinates for U(p,q). The compact group is given by a
separating family of real points. The two identifications with matrices
and the real involutions are those in UnitaryMatrixCoordinates. -/
structure UnitaryPair (p q : ℕ) where
  A₀ : Type
  [ring : CommRing A₀]
  [hopf : HopfAlgebra ℝ A₀]
  g : Type
  [lieRing : LieRing g]
  [lieAlg : LieAlgebra ℂ g]
  pair : GKCoordinates (ℂ ⊗[ℝ] A₀) g
  [algebraic : pair.Presentation]
  context : UnitarySignatureContext pair p q
  coords : UnitaryMatrixCoordinates context
  highest : coords.HasStandardCompactTypes
  K : Type
  [group : Group K]
  [topology : TopologicalSpace K]
  [topGroup : IsTopologicalGroup K]
  [t2 : T2Space K]
  [compact : CompactSpace K]
  [measurable : MeasurableSpace K]
  [borel : BorelSpace K]
  points : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)
  separate : SeparatingPointFamily fun k ↦ (points k).ofConv
  real : ∀ k, context.conjugation.coordinate.point (points k) = points k
  continuous : ∀ a, Continuous fun k ↦ (points k).ofConv a

attribute [instance] UnitaryPair.ring UnitaryPair.hopf UnitaryPair.lieRing UnitaryPair.lieAlg
  UnitaryPair.algebraic UnitaryPair.group UnitaryPair.topology UnitaryPair.topGroup UnitaryPair.t2
  UnitaryPair.compact UnitaryPair.measurable UnitaryPair.borel

/-- The dominant integral compact weights, in the order of the two rows. -/
abbrev Dominant (p q : ℕ) := {μ : UnitaryWeight p q // μ.IsDominantIntegral}

variable {p q : ℕ}

/-- The half-sum of the standard positive roots, with indices beginning at zero. -/
def rho (n : ℕ) (i : Fin n) : ℝ := ((n : ℝ) - 1 - 2 * (i.val : ℝ)) / 2

/-- The permutation may be arbitrary and repeated coordinates are allowed. -/
def ShiftedIntegral {n : ℕ} (Λ : Fin n → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ), ∀ i, Λ (σ i) = rho n i + (m i : ℝ)

/-- A change by a root in one row. -/
def move {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) : Fin n → ℝ :=
  fun k ↦ a k + (if k = i then 1 else 0) - (if k = j then 1 else 0)

def upper (τ : UnitaryWeight p q) (i j : Fin p) : UnitaryWeight p q :=
  ⟨move τ.top i j, τ.bottom⟩

def lower (τ : UnitaryWeight p q) (i j : Fin q) : UnitaryWeight p q :=
  ⟨τ.top, move τ.bottom i j⟩

/-- The four kinds of changes in (1). Dominance is imposed separately. -/
def First (τ μ : UnitaryWeight p q) : Prop :=
  (∃ (i : Fin p) (j : Fin q), μ = τ.shift .plus i j ∨ μ = τ.shift .minus i j) ∨
  (∃ i j : Fin p, i < j ∧ μ = upper τ i j) ∨
  (∃ i j : Fin q, i < j ∧ μ = lower τ i j)

namespace UnitaryPair

variable (G : UnitaryPair p q)

abbrev rep (μ : Dominant p q) : CompactType G.A₀ :=
  G.context.compactType μ.1 μ.2

abbrev Form (X : Representations.{0} G.pair) := X.InvariantHermitianForm G.context.conjugation

variable (X : Representations.{0} G.pair)

/-- The real infinitesimal character is measured on the center of U(gl(p+q))
using the Verma module of highest weight Λ − ρ. -/
def IntegralCharacter : Prop :=
  ∃ Λ : Fin (p + q) → ℝ, G.coords.HasMatrixInfinitesimalCharacter X Λ ∧ ShiftedIntegral Λ

def Occurs (μ : Dominant p q) : Prop := (G.rep μ).Occurs X.coaction

def space (μ : Dominant p q) : Submodule ℂ X.V := (G.rep μ).isotypic X.coaction

/-- This is the dimension of Hom_K(V_μ,X), not the dimension of X[μ]. -/
def multiplicity (μ : Dominant p q) : ℕ :=
  letI := (G.rep μ).action
  letI := X.coaction
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) (Fin (G.rep μ).dim → ℂ) X.V)

def Lowest (τ : Dominant p q) : Prop :=
  G.Occurs X τ ∧ ∀ μ : Dominant p q, G.Occurs X μ → τ.val.cost ≤ μ.val.cost

def PositiveAt (H : G.Form X) (μ : Dominant p q) : Prop :=
  ∀ v ∈ G.space X μ, v ≠ 0 → 0 < (H.toForm v v).re

def NonnegativeAt (H : G.Form X) (μ : Dominant p q) : Prop :=
  ∀ v ∈ G.space X μ, 0 ≤ (H.toForm v v).re

def NegativeAt (H : G.Form X) (μ : Dominant p q) : Prop :=
  ∃ v ∈ G.space X μ, (H.toForm v v).re < 0

def FirstTests (H : G.Form X) (τ : Dominant p q) : Prop :=
  ∀ μ : Dominant p q, First τ.val μ.val → G.NonnegativeAt X H μ

/-- The exact assertion of Theorem 1.1 for the given group. -/
def Theorem11 : Prop :=
  ∀ (Y : Representations.{0} G.pair)
    (_ : Y.IsHarishChandra) (_ : Y.IsIrreducible)
    (_ : G.IntegralCharacter Y) (H : G.Form Y) (τ : Dominant p q),
    G.Lowest Y τ → G.multiplicity Y τ = 1 → G.PositiveAt Y H τ →
      (Y.IsUnitarizable G.context.conjugation ↔ G.FirstTests Y H τ)

end UnitaryPair
end Upq
