import Upq.Datum
import Upq.Forms

/-! # The finite family in Section 20 -/

noncomputable section
open ClassicalFPP
namespace Upq

theorem first_finite {p q : ℕ} (τ : UnitaryWeight p q) :
    {μ : UnitaryWeight p q | First τ μ}.Finite := by
  let plus := fun ij : Fin p × Fin q ↦ τ.shift .plus ij.1 ij.2
  let minus := fun ij : Fin p × Fin q ↦ τ.shift .minus ij.1 ij.2
  let up := fun ik : Fin p × Fin p ↦ upper τ ik.1 ik.2
  let down := fun jl : Fin q × Fin q ↦ lower τ jl.1 jl.2
  apply ((Set.finite_range plus).union ((Set.finite_range minus).union
    ((Set.finite_range up).union (Set.finite_range down)))).subset
  rintro μ (⟨i, j, rfl | rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩)
  · exact .inl ⟨(i, j), rfl⟩
  · exact .inr (.inl ⟨(i, j), rfl⟩)
  · exact .inr (.inr (.inl ⟨(i, j), rfl⟩))
  · exact .inr (.inr (.inr ⟨(i, j), rfl⟩))

namespace Datum

variable (D : Datum)

/-- The occurring part of the list in (1). -/
def firstTypes : Set D.Weight :=
  {μ | D.G.Occurs D.X μ ∧ First D.τ.val μ.val}

theorem firstTypes_finite : D.firstTypes.Finite := by
  have h : {μ : D.Weight | First D.τ.val μ.val}.Finite :=
    (first_finite D.τ.val).preimage (f := Subtype.val) Subtype.val_injective.injOn
  exact h.subset fun _ hμ ↦ hμ.2

/-- The hypotheses on the finite family in Corollary 4.3. -/
structure Family where
  types : Set D.Weight
  finite : types.Finite
  occurs : ∀ μ ∈ types, D.G.Occurs D.X μ
  lowest : D.τ ∈ types
  first : D.firstTypes ⊆ types

/-- A finite family of occurring types can be enlarged to include the lowest
type and all the occurring first types. -/
def enlarge (S : Set D.Weight) (hs : S.Finite)
    (ho : ∀ μ ∈ S, D.G.Occurs D.X μ) : D.Family where
  types := insert D.τ (S ∪ D.firstTypes)
  finite := (hs.union D.firstTypes_finite).insert _
  occurs := by
    rintro μ (rfl | h | h)
    · exact D.lowest.1
    · exact ho μ h
    · exact h.1
  lowest := .inl rfl
  first := fun _ h ↦ .inr (.inr h)

/-- The family {τ,μ} ∪ {occurring first types} used in Section 20. -/
def testFamily (μ : D.Weight) (ho : D.G.Occurs D.X μ) : D.Family :=
  D.enlarge {μ} (Set.finite_singleton μ) (by rintro _ rfl; exact ho)

theorem mem_testFamily (μ : D.Weight) (ho : D.G.Occurs D.X μ) :
    μ ∈ (D.testFamily μ ho).types := .inr (.inl rfl)

/-- The chosen negative square survives every transport of this family
which preserves negativity on each member. -/
theorem reduced_of_transport (μ : D.Weight) (bad : D.Bad μ)
    (Z : Datum) (hz : Z.InRange) (tests : Z.CompactTests)
    (f : {ν // ν ∈ (D.testFamily μ (D.G.occurs_of_negative D.X D.H bad.2)).types} → Z.Weight)
    (fixed : ∀ ν, Z.UpperFixed (f ν))
    (sign : ∀ ν, D.G.NegativeAt D.X D.H ν.val → Z.G.NegativeAt Z.X Z.H (f ν)) :
    Reduced := by
  let ν := (⟨μ, D.mem_testFamily μ (D.G.occurs_of_negative D.X D.H bad.2)⟩ :
    {ν // ν ∈ (D.testFamily μ (D.G.occurs_of_negative D.X D.H bad.2)).types})
  exact ⟨Z, hz, f ν, fixed ν, tests, sign ν bad.2⟩

end Datum
end Upq
