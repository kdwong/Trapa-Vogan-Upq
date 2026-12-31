import Upq.FactorAction
import Upq.Forms

/-! # Compact representation theory used with the two defining factors

The circle weights are integral. Only the elementary matrices internal to
a row enter the compact action. The other values of E are unrestricted.
The comparison with compact coactions is stated below. -/

noncomputable section
open ClassicalFPP
namespace Upq
namespace Compact
open TensorPair
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A diagonal weight vector of an integral weight. -/
def IntegralVector (E : Action p q V) (x : V) : Prop :=
  ∃ z : Index p q → ℤ, ∀ i, E i i x = (z i : ℂ) • x

/-- A locally finite representation of gl(p) ⊕ gl(q) with algebraic
torus action. The span is algebraic, so every vector is a finite sum. -/
structure Rational (E : Action p q V) : Prop where
  bracket : ∀ i j k l, sign i = sign j → sign k = sign l → ∀ x,
    E i j (E k l x) - E k l (E i j x) =
      (if j = k then E i l x else 0) - (if i = l then E k j x else 0)
  finite : ∀ x, ∃ U : Submodule ℂ V, x ∈ U ∧ Stable E U ∧ FiniteDimensional ℂ U
  integral : ∀ x, x ∈ Submodule.span ℂ {v | IntegralVector E v}

/-- The canonical isotypic projections for a locally finite module. -/
structure Resolution (E : Action p q V) where
  proj : Dominant p q → Module.End ℂ V
  equivariant : ∀ μ, Intertwines E E (proj μ)
  natural : ∀ μ (S : Submodule ℂ V), Stable E S → ∀ x ∈ S, proj μ x ∈ S
  mem : ∀ μ x, proj μ x ∈ isotype E μ
  fixed : ∀ μ x, x ∈ isotype E μ → proj μ x = x
  other : ∀ μ ν, μ ≠ ν → ∀ x ∈ isotype E ν, proj μ x = 0
  highest_in : ∀ μ (S : Submodule ℂ V), Stable E S → S ≤ isotype E μ → S ≠ ⊥ →
    ∃ x ∈ S, x ∈ highest E μ ∧ x ≠ 0
  expansion : ∀ x, ∃ t : Finset (Dominant p q), ∀ s : Finset (Dominant p q), t ⊆ s →
    ∑ μ ∈ s, proj μ x = x

def copies (ι : Type) (S : Submodule ℂ V) : Submodule ℂ (ι → V) where
  carrier := {x | ∀ i, x i ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' hx hy i := S.add_mem (hx i) (hy i)
  smul_mem' c _ hx i := S.smul_mem c (hx i)

def Pure (E : Action p q V) (μ : Dominant p q) (S : Submodule ℂ V) : Prop :=
  Stable E S ∧ S ≤ isotype E μ

def weightSpace (E : Action p q V) (μ : Dominant p q) (S : Submodule ℂ V) :=
  highest E μ ⊓ S

/-- Add one box for the defining representation, subtract one for its dual. -/
def Step (d : ℤ) (μ ν : Dominant p q) : Prop :=
  ∃ i : Index p q, ν.val = singleChange μ.val i d

/-- Multiplicity-free tensoring of a single simple type. For an arbitrary
isotypic sum, exactly the same multiplicity spaces occur once. -/
def Pieri (E : Action p q V) (F : Action p q (Index p q → V)) (d : ℤ) : Prop :=
  ∀ (μ ν : Dominant p q) (S : Submodule ℂ V), Pure E μ S →
    (Step d μ ν → Nonempty
      (weightSpace E μ S ≃ₗ[ℂ] weightSpace F ν (copies (Index p q) S))) ∧
    (¬ Step d μ ν → weightSpace F ν (copies (Index p q) S) = ⊥)

end Compact

open Upq.Compact
variable {p q : ℕ}

namespace UnitaryPair
variable (G : UnitaryPair p q) (T : Representations.{0} G.pair)

abbrev hw (μ : Dominant p q) := Upq.Compact.highest (G.units T) μ

/-- Admissibility of the whole compact group implies finite dimension of
each isotypic component, including those of multiplicity greater than one. -/
theorem finite_space (hc : T.IsHarishChandra) (μ : Dominant p q) :
    FiniteDimensional ℂ (G.space T μ) :=
  (G.rep μ).isotypic_finite T.coaction G.algebraic.separates (T.admissible hc)

end UnitaryPair

end Upq
