import ClassicalFPP.RelativePBWBalance
import ClassicalFPP.ExteriorLieAction
import ClassicalFPP.EnvelopingChainFiltration
import Mathlib.LinearAlgebra.Finsupp.Supported

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
  (H : LieSubalgebra ℂ g) {P : Submodule ℂ g} (hP : IsCompl P H.toSubmodule)
  (b : Module.Basis I ℂ P) (e : Module.Basis J ℂ H)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "W" => g ⧸ H.toSubmodule
local instance relativeCoordinateChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains g U n) := TensorProduct.addCommGroup
local instance relativeCoordinateQuotientChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains W U n) := TensorProduct.addCommGroup

private abbrev adjointBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
private theorem hClosed (x y : H) : adjointBracket (x : g) (y : g) ∈ H.toSubmodule :=
  H.lie_mem x.property y.property

theorem relativeDiagonal_eq_balance (n : ℕ) :
    quotientDiagonalRelations H.toSubmodule n envelopingChainAction adjointBracket (hClosed H) =
      envelopingBalanceRelations H (relativeExteriorAction H n) := by
  apply iSup_congr
  intro x
  congr 1
  apply TensorProduct.ext'
  intro w u
  have hj : (TauCeti.UniversalEnvelopingAlgebra.map ℂ H.incl)
      (UniversalEnvelopingAlgebra.ι ℂ x) = (UniversalEnvelopingAlgebra.ι ℂ) (x : g) :=
    TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ H.incl x
  rw [envelopingBalancing_tmul, hj, sub_eq_add_neg]
  change _ + w ⊗ₜ[ℂ] (-(u * (UniversalEnvelopingAlgebra.ι ℂ) (x : g))) = _
  rw [TensorProduct.tmul_neg, LinearMap.rTensor_tmul]
  rfl

/-- The exterior coordinates of each relative chain, with a vector at each complement monomial. -/
def relativeEnvelopingPBWCoordinates (n : ℕ) :
    RelativeChains envelopingChainAction adjointBracket H.toSubmodule n ≃ₗ[ℂ]
      ((I →₀ ℕ) →₀ ⋀[ℂ]^n W) :=
  (relativeChainQuotientEquiv H.toSubmodule n envelopingChainAction adjointBracket (hClosed H)).trans
    ((Submodule.quotEquivOfEq _ _ (relativeDiagonal_eq_balance H n)).trans
      (relativePBWBalanceEquiv H hP b e (relativeExteriorAction H n)))

local notation "E" => relativeEnvelopingPBWCoordinates H hP b e
local notation "RelChain" => RelativeChains envelopingChainAction adjointBracket H.toSubmodule
private abbrev qChain (n : ℕ) : Chains g U n →ₗ[ℂ] RelChain n :=
  (relativeChainRelations envelopingChainAction adjointBracket H.toSubmodule n).mkQ

theorem relativeEnvelopingPBWCoordinates_tmul (n : ℕ) (w : ⋀[ℂ]^n g) (u : U) :
    E n (qChain H n (w ⊗ₜ[ℂ] u)) =
      relativePBWReduction H hP b e (relativeExteriorAction H n)
        (exteriorPower.map n H.toSubmodule.mkQ w ⊗ₜ[ℂ] u) := rfl

theorem relativeEnvelopingPBWCoordinates_monomial (n : ℕ) (w : ⋀[ℂ]^n g) (α : I →₀ ℕ) :
    E n (qChain H n (w ⊗ₜ[ℂ] complementPBWMonomial b α)) =
      Finsupp.single α (exteriorPower.map n H.toSubmodule.mkQ w) := by
  exact (relativeEnvelopingPBWCoordinates_tmul H hP b e n w _).trans
    (relativePBWReduction_monomial H hP b e (relativeExteriorAction H n) α _)

/-- The coefficient filtration is exactly the bound on the degrees of the complement exponents. -/
theorem relativeEnvelopingPBWCoordinates_map_filtration (n k : ℕ) :
    (relativeEnvelopingChainFiltration H n k).map (E n).toLinearMap =
      Finsupp.supported (⋀[ℂ]^n W) ℂ {α | α.degree ≤ k} := by
  classical
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, relativeEnvelopingChainFiltration, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, u, hu, rfl⟩
    change E n (qChain H n (exteriorPower.ιMulti ℂ n w ⊗ₜ[ℂ] u)) ∈
      Finsupp.supported (⋀[ℂ]^n W) ℂ {α | α.degree ≤ k}
    rw [relativeEnvelopingPBWCoordinates_tmul]
    apply (Finsupp.mem_supported' ℂ _).mpr
    intro α hα
    have hz : relativePBWCoordinates H hP b e u α = 0 := by
      apply e.pbwBasis.repr.injective
      apply Finsupp.ext
      intro β
      rw [map_zero, Finsupp.zero_apply]
      by_contra hn
      have hd := (relativePBWCoordinates_mem_filtration_iff H hP b e u k).mp hu α β hn
      exact hα (by change α.degree ≤ k; omega)
    rw [relativePBWReduction_tmul, hz, map_zero, LinearMap.zero_apply]
  · intro z hz
    rw [← Finsupp.sum_single z]
    apply Submodule.sum_mem
    intro α hα
    have hd : α.degree ≤ k := (Finsupp.mem_supported ℂ z).mp hz hα
    obtain ⟨w, hw⟩ := exteriorPower.map_surjective H.toSubmodule.mkQ_surjective (z α)
    have hu : complementPBWMonomial b α ∈ pbwFiltration ℂ g k := by
      apply pbwFiltration_mono ℂ g (show α.toMultiset.card ≤ k by simpa only [Finsupp.card_toMultiset_eq_degree] using hd)
      simpa only [Multiset.length_sort] using
        pbwMonomial_mem_pbwFiltration ℂ g (fun j ↦ (b j : g)) (α.toMultiset.sort (· ≤ ·))
    have hchain : w ⊗ₜ[ℂ] complementPBWMonomial b α ∈ envelopingChainFiltration n k :=
      envelopingChainFiltration_tmul w hu
    have hrel : qChain H n (w ⊗ₜ[ℂ] complementPBWMonomial b α) ∈ relativeEnvelopingChainFiltration H n k :=
      Submodule.mem_map_of_mem hchain
    exact ⟨_, hrel, (relativeEnvelopingPBWCoordinates_monomial H hP b e n w α).trans
      (congrArg (Finsupp.single α) hw)⟩

end ClassicalFPP.LieCochain
