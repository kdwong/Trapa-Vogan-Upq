import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import Mathlib.LinearAlgebra.Finsupp.Defs

noncomputable section

namespace ClassicalFPP

open TauCeti.UniversalEnvelopingAlgebra

variable {k g I J : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  [LinearOrder I] [LinearOrder J] (H : LieSubalgebra k g) {P : Submodule k g}
  (hP : IsCompl P H.toSubmodule) (b : Module.Basis I k P) (e : Module.Basis J k H)

local notation "U" => UniversalEnvelopingAlgebra k
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map k H.incl

/-- The ordered monomial formed by the chosen complement basis alone. -/
abbrev complementPBWMonomial (a : I →₀ ℕ) : U g :=
  pbwMonomial k g (fun i ↦ (b i : g)) (a.toMultiset.sort (· ≤ ·))

/-- Relative PBW coordinates with coefficients in the enveloping algebra of the subalgebra. -/
def relativePBWCoordinates : U g ≃ₗ[k] ((I →₀ ℕ) →₀ U H) :=
  (H.relativePBWBasis hP b e).repr.trans
    ((Finsupp.curryLinearEquiv k).trans (Finsupp.mapRange.linearEquiv e.pbwBasis.repr.symm))

@[simp] theorem relativePBWCoordinates_factor (a : I →₀ ℕ) (v : U H) :
    relativePBWCoordinates H hP b e (complementPBWMonomial b a * inc v) = Finsupp.single a v := by
  let E := relativePBWCoordinates H hP b e
  let L := (LinearMap.mulLeft k (complementPBWMonomial b a)).comp (inc).toLinearMap
  have he : E.toLinearMap.comp L = Finsupp.lsingle a := by
    apply e.pbwBasis.ext
    intro c
    change E (complementPBWMonomial b a * inc (e.pbwBasis c)) = Finsupp.single a (e.pbwBasis c)
    rw [← H.relativePBWBasis_apply hP b e a c]
    simp only [E, relativePBWCoordinates, LinearEquiv.trans_apply, Module.Basis.repr_self,
      Finsupp.mapRange.linearEquiv_apply]
    change Finsupp.mapRange e.pbwBasis.repr.symm e.pbwBasis.repr.symm.map_zero
      (Finsupp.curry (Finsupp.single (a, c) 1)) = _
    rw [Finsupp.curry_single, Finsupp.mapRange_single, Module.Basis.repr_symm_single_one]
  exact LinearMap.congr_fun he v

/-- Right multiplication by the subalgebra acts on each relative PBW coefficient by right multiplication. -/
theorem relativePBWCoordinates_right_mul (u : U g) (v : U H) :
    relativePBWCoordinates H hP b e (u * inc v) =
      Finsupp.mapRange (fun c ↦ c * v) (zero_mul _) (relativePBWCoordinates H hP b e u) := by
  let E := relativePBWCoordinates H hP b e
  let M := LinearMap.mulRight k (inc v)
  let N := Finsupp.mapRange.linearMap (α := I →₀ ℕ) (LinearMap.mulRight k v)
  have h : E.toLinearMap.comp M = N.comp E.toLinearMap := by
    apply (H.relativePBWBasis hP b e).ext
    rintro ⟨a, c⟩
    rw [H.relativePBWBasis_apply hP b e]
    change E (complementPBWMonomial b a * inc (e.pbwBasis c) * inc v) =
      Finsupp.mapRange (fun z ↦ z * v) (zero_mul _)
        (E (complementPBWMonomial b a * inc (e.pbwBasis c)))
    have he : inc (e.pbwBasis c * v) = inc (e.pbwBasis c) * inc v := map_mul inc _ _
    dsimp only [E]
    rw [mul_assoc, ← he, relativePBWCoordinates_factor H hP b e,
      relativePBWCoordinates_factor H hP b e, Finsupp.mapRange_single]
  exact LinearMap.congr_fun h u

/-- Filtration degree is the sum of the degrees of the complement and subalgebra exponents. -/
theorem relativePBWCoordinates_mem_filtration_iff (u : U g) (p : ℕ) :
    u ∈ pbwFiltration k g p ↔ ∀ (a : I →₀ ℕ) (c : J →₀ ℕ),
      e.pbwBasis.repr (relativePBWCoordinates H hP b e u a) c ≠ 0 → a.degree + c.degree ≤ p := by
  have he (a : I →₀ ℕ) (c : J →₀ ℕ) :
      e.pbwBasis.repr (relativePBWCoordinates H hP b e u a) c =
        (H.relativePBWBasis hP b e).repr u (a, c) := by
    simp only [relativePBWCoordinates, LinearEquiv.trans_apply, Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_apply, LinearEquiv.apply_symm_apply]
    rfl
  simp only [H.mem_pbwFiltration_iff_relativePBWBasis_repr hP b e,
    Finsupp.mem_support_iff, he, Prod.forall]

end ClassicalFPP
