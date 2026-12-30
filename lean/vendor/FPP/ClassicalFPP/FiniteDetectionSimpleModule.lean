import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

variable {A M : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M]
  [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] [Nontrivial M]

/-- A finite-dimensional subspace meeting every nonzero submodule gives a simple
submodule. This supplies the existence step for a factor in Corollary 10.2. -/
theorem exists_simple_submodule_of_finite_detection
    (E : Submodule ℂ M) [FiniteDimensional ℂ E]
    (hE : ∀ S : Submodule A M, S ≠ ⊥ →
      (S.restrictScalars ℂ).comap E.subtype ≠ ⊥) :
    ∃ S : Submodule A M, IsSimpleModule A S := by
  classical
  let C (S : Submodule A M) : Submodule ℂ E := (S.restrictScalars ℂ).comap E.subtype
  have hex : ∃ n : ℕ, ∃ S : Submodule A M, S ≠ ⊥ ∧ Module.finrank ℂ (C S) = n :=
    ⟨_, ⊤, top_ne_bot, rfl⟩
  obtain ⟨S, hS, hd⟩ := Nat.find_spec hex
  have hmin (N : Submodule A M) (hN : N ≠ ⊥) :
      Module.finrank ℂ (C S) ≤ Module.finrank ℂ (C N) := by
    rw [hd]
    exact Nat.find_min' hex ⟨N, hN, rfl⟩
  let T := Submodule.span A (E.subtype '' (C S : Set E))
  have hTS : T ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    exact he
  have hCT : C S ≤ C T := by
    intro e he
    exact Submodule.subset_span ⟨e, he, rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨e, he, he₀⟩ := (C S).ne_bot_iff.mp (hE S hS)
    intro hz
    have hm : e.val ∈ T := hCT he
    have hez : e.val = 0 := by simpa only [hz, Submodule.mem_bot] using hm
    exact he₀ (Subtype.ext hez)
  refine ⟨T, isSimpleModule_iff_isAtom.mpr ?_⟩
  rw [isAtom_iff_le_of_ge]
  refine ⟨hT, ?_⟩
  intro N hN hNT
  have hNS : N ≤ S := hNT.trans hTS
  have hCN : C N ≤ C S := fun _ he => hNS he
  have heq : C N = C S := Submodule.eq_of_le_of_finrank_le hCN (hmin N hN)
  apply Submodule.span_le.mpr
  rintro _ ⟨e, he, rfl⟩
  have heN : e ∈ C N := heq.symm ▸ he
  exact heN

end ClassicalFPP
