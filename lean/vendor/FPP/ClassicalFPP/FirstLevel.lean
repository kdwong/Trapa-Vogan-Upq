import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.IsotypicEvaluation

/-! The space in Definition 2.1, for a supplied family of compact types.
In the application the labels exhaust the irreducible rational compact types,
and the cost is the squared Vogan norm. Only the last theorem concerns signs.

Blueprint: classical_fpp.first_level_core
-/

noncomputable section

namespace ClassicalFPP

open Langlands.RealCoveringGroups

variable {K X P : Type*} [Group K] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup P] [Module ℂ P]

def Occurs {F V : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) : Prop :=
  ∃ f : τ.IntertwiningMap ρ, f ≠ 0

def isotypic {F : Type*} [AddCommGroup F] [Module ℂ F]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K X) : Submodule ℂ X :=
  (multiplicityEvaluation τ ρ).range

theorem isotypic_eq_bot_of_absent {F : Type*} [AddCommGroup F] [Module ℂ F]
    {τ : Representation ℂ K F} {ρ : Representation ℂ K X} (h : ¬ Occurs τ ρ) :
    isotypic τ ρ = ⊥ := by
  have hz (f : τ.IntertwiningMap ρ) : f = 0 := by
    by_contra hf
    exact h ⟨f, hf⟩
  have he : multiplicityEvaluation τ ρ = 0 := by
    apply TensorProduct.ext'
    intro f v
    rw [hz f]
    rfl
  simp [isotypic, he]

variable {ι : Type*} {F : ι → Type*}
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
  (types : (i : ι) → Representation ℂ K (F i))
  (ρ : Representation ℂ K X) (pRep : Representation ℂ K P) (cost : ι → ℝ)

def IsLowest (i : ι) : Prop :=
  Occurs (types i) ρ ∧ ∀ j, Occurs (types j) ρ → cost i ≤ cost j

def firstLevel : Submodule ℂ X :=
  ⨆ j, ⨆ (_ : ∃ i, IsLowest types ρ cost i ∧
      (j = i ∨ Occurs (types j) ((types i).tprod pRep))), isotypic (types j) ρ

theorem isotypic_le_firstLevel {i j : ι} (hi : IsLowest types ρ cost i)
    (hj : j = i ∨ Occurs (types j) ((types i).tprod pRep)) :
    isotypic (types j) ρ ≤ firstLevel types ρ pRep cost :=
  le_iSup_of_le j (le_iSup_of_le (Exists.intro i (And.intro hi hj)) le_rfl)

def IndefiniteOn (h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (S : Submodule ℂ X) : Prop :=
  ∃ v ∈ S, ∃ w ∈ S, 0 < (h v v).re ∧ (h w w).re < 0

theorem indefinite_firstLevel_of_witnesses
    (h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) {i j : ι} (hi : IsLowest types ρ cost i)
    (hj : Occurs (types j) ((types i).tprod pRep))
    {v w : X} (hv : v ∈ isotypic (types i) ρ) (hw : w ∈ isotypic (types j) ρ)
    (hp : 0 < (h v v).re) (hn : (h w w).re < 0) :
    IndefiniteOn h (firstLevel types ρ pRep cost) :=
  ⟨v, isotypic_le_firstLevel types ρ pRep cost hi (Or.inl rfl) hv,
   w, isotypic_le_firstLevel types ρ pRep cost hi (Or.inr hj) hw, hp, hn⟩

end ClassicalFPP
