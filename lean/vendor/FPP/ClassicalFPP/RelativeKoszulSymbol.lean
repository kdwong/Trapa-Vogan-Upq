import ClassicalFPP.EnvelopingChainFiltration
import ClassicalFPP.PBWLeadingMultiplication

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "j" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
private abbrev bracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
local notation "mon" => orderedPBWMonomial (R := ℂ)

local instance : AddCommGroup (Chains g U n) := TensorProduct.addCommGroup

/-- The Koszul expression on a chain of generators in an ordered family. -/
def envelopingKoszulExpression (e : I → g) (a : I →₀ ℕ) {n : ℕ} (v : Fin (n + 1) → I) :
    Chains g U n :=
  ∑ t : Fin (n + 1), (-1 : ℤ) ^ (t : ℕ) •
    (exteriorPower.ιMulti ℂ n (t.removeNth (e ∘ v)) ⊗ₜ[ℂ] mon e (a + Finsupp.single (v t) 1))

private theorem coefficientAction_sub_koszul_mem (e : I → g) (a : I →₀ ℕ) {n : ℕ} (v : Fin (n + 1) → I) :
    actionDifferential (dualCoefficientAction (E := Chains g U n) envelopingChainAction)
      (universalCochain n) (e ∘ v) (mon e a) - envelopingKoszulExpression e a v ∈
        envelopingChainFiltration n a.toMultiset.card := by
  rw [actionDifferential_apply, LinearMap.sum_apply, envelopingKoszulExpression, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro t _
  simp only [LinearMap.smul_apply, dualCoefficientAction_apply, cochainOfMap_apply,
    LinearMap.id_apply, envelopingChainAction_apply, TensorProduct.tmul_neg, neg_neg, Function.comp_apply]
  rw [← smul_sub, ← TensorProduct.tmul_sub]
  exact (envelopingChainFiltration n a.toMultiset.card).toAddSubgroup.zsmul_mem
    (Submodule.subset_span ⟨_, _, orderedPBWMonomial_mul_generator_leading e a (v t), rfl⟩) _

/-- The boundary of an ordered-monomial chain agrees with the Koszul expression to leading order. -/
theorem envelopingBoundary_sub_koszul_mem (e : I → g) (a : I →₀ ℕ) {n : ℕ} (v : Fin (n + 1) → I) :
    boundary envelopingChainAction bracket n (exteriorPower.ιMulti ℂ (n + 1) (e ∘ v) ⊗ₜ[ℂ] mon e a) -
      envelopingKoszulExpression e a v ∈ envelopingChainFiltration n a.toMultiset.card := by
  rw [boundary_apply]
  cases n with
  | zero => exact coefficientAction_sub_koszul_mem e a v
  | succ n =>
    have hu : mon e a ∈ pbwFiltration ℂ g a.toMultiset.card := by
      simpa only [Multiset.length_sort] using
        pbwMonomial_mem_pbwFiltration ℂ g e (a.toMultiset.sort (· ≤ ·))
    have hb := bracketDifferential_enveloping_mem (e ∘ v) hu
    have ha := coefficientAction_sub_koszul_mem e a v
    have he : differential (dualCoefficientAction (E := Chains g U (n + 1)) envelopingChainAction) bracket (n + 1)
        (universalCochain (n + 1)) (e ∘ v) (mon e a) =
      actionDifferential (dualCoefficientAction (E := Chains g U (n + 1)) envelopingChainAction)
          (universalCochain (n + 1)) (e ∘ v) (mon e a) -
        bracketDifferential bracket (universalCochain (n + 1)) (e ∘ v) (mon e a) := rfl
    rw [he, sub_right_comm]
    exact Submodule.sub_mem _ ha hb

variable (H : LieSubalgebra ℂ g)

local notation "Q" => relativeChainRelations envelopingChainAction bracket H.toSubmodule
private abbrev relBoundary (n : ℕ) :=
  relativeBoundary envelopingChainAction bracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

/-- The same leading boundary formula holds after imposing the relative relations. -/
theorem relativeEnvelopingBoundary_sub_koszul_mem (e : I → g) (a : I →₀ ℕ) {n : ℕ} (v : Fin (n + 1) → I) :
    relBoundary H n ((Q (n + 1)).mkQ (exteriorPower.ιMulti ℂ (n + 1) (e ∘ v) ⊗ₜ[ℂ] mon e a)) -
      (Q n).mkQ (envelopingKoszulExpression e a v) ∈ relativeEnvelopingChainFiltration H n a.toMultiset.card := by
  change (Q n).mkQ (boundary envelopingChainAction bracket n
      (exteriorPower.ιMulti ℂ (n + 1) (e ∘ v) ⊗ₜ[ℂ] mon e a)) -
      (Q n).mkQ (envelopingKoszulExpression e a v) ∈ _
  rw [← map_sub]
  exact Submodule.mem_map_of_mem (envelopingBoundary_sub_koszul_mem e a v)

end ClassicalFPP.LieCochain
