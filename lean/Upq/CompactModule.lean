import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Ring

/-! # Compact modules for a single unitary group

The torus weights are written in an orthonormal basis of the defining
representation. The norm on the finite-dimensional module is independent
of the Hermitian form of the induced representation. -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular

abbrev Weight (n : ℕ) := Fin n → ℤ

/-- A finite-dimensional inner product space with a system of operators.
The compact differential conditions are imposed in Rational below. -/
structure Space (n : ℕ) where
  V : Type
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]
  E : Fin n → Fin n → Module.End ℂ V

attribute [instance] Space.norm Space.inner Space.finite

variable {n : ℕ}

def box (i : Fin n) : Weight n := fun k ↦ if k = i then 1 else 0

def First (γ δ : Weight n) : Prop :=
  Antitone δ ∧ ∃ i j : Fin n, i < j ∧ δ = γ + box i - box j

def Subtract (γ δ : Weight n) : Prop :=
  Antitone δ ∧ ∃ j, δ = γ - box j

/-- A linear map takes a span into any submodule containing the images of the generators. -/
theorem map_mem_of_span {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) {S : Set V} {T : Submodule ℂ W} {v : V} (hv : v ∈ Submodule.span ℂ S)
    (h : ∀ x ∈ S, f x ∈ T) : f v ∈ T := by
  have le : Submodule.span ℂ S ≤ T.comap f := Submodule.span_le.mpr fun x hx ↦ h x hx
  exact le hv

namespace Space
variable (L : Space n)

/-- The simultaneous weight space for the diagonal matrix units. -/
def weight (γ : Weight n) : Submodule ℂ L.V where
  carrier := {x | ∀ i, L.E i i x = (γ i : ℂ) • x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i; rw [map_add,hx i,hy i,smul_add]
  smul_mem' := by intro c x hx i; rw [map_smul,hx i,smul_comm]

theorem mem_weight (γ : Weight n) (x : L.V) :
    x ∈ L.weight γ ↔ ∀ i, L.E i i x = (γ i : ℂ) • x := Iff.rfl

structure Rational : Prop where
  bracket : ∀ i j k l x, L.E i j (L.E k l x) - L.E k l (L.E i j x) =
    (if j = k then L.E i l x else 0) - (if i = l then L.E k j x else 0)
  hermitian : ∀ i j x y, ⟪L.E i j x,y⟫_ℂ = ⟪x,L.E j i y⟫_ℂ
  integral : ∀ x, x ∈ Submodule.span ℂ {v | ∃ γ, v ∈ L.weight γ}

def Stable (S : Submodule ℂ L.V) := ∀ i j, ∀ x ∈ S, L.E i j x ∈ S

/-- A simple compact module with specified highest weight. -/
structure Simple (δ : Weight n) : Prop where
  rational : L.Rational
  dominant : Antitone δ
  irreducible : ∀ S, L.Stable S → S ≠ ⊥ → S = ⊤
  highest : ∃ x ∈ L.weight δ, x ≠ 0 ∧ ∀ i j, i < j → L.E i j x = 0

variable {L}

theorem Stable.span {S : Set L.V} (h : ∀ i j, ∀ v ∈ S, L.E i j v ∈ Submodule.span ℂ S) :
    L.Stable (Submodule.span ℂ S) :=
  fun i j _ hv ↦ map_mem_of_span (L.E i j) hv (h i j)

theorem Simple.mem_stable {δ : Weight n} (h : L.Simple δ) {S : Submodule ℂ L.V}
    (hs : L.Stable S) {x : L.V} (hx : x ≠ 0) (hm : x ∈ S) (v : L.V) : v ∈ S := by
  rw [h.irreducible S hs ((Submodule.ne_bot_iff _).mpr ⟨x,hm,hx⟩)]
  exact Submodule.mem_top

/-- A nonzero vector tests whether an intertwiner has image in a stable subspace. -/
theorem Simple.stable_image {N : Space n} {δ : Weight n} (h : L.Simple δ)
    (f : L.V →ₗ[ℂ] N.V) (hf : ∀ i j u, N.E i j (f u) = f (L.E i j u))
    {S : Submodule ℂ N.V} (hs : N.Stable S) {x : L.V} (hx : x ≠ 0) (hm : f x ∈ S)
    (v : L.V) : f v ∈ S := by
  refine h.mem_stable (S := S.comap f) ?_ hx hm v
  intro i j u hu
  change f (L.E i j u) ∈ S
  rw [← hf]
  exact hs i j _ hu

end Space
end Upq.Angular
