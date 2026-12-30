import ClassicalFPP.EnvelopingChainResolution
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ιg" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
private abbrev filtrationBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
local notation "b" => filtrationBracket (g := g)

local instance filteredChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains g U n) :=
  TensorProduct.addCommGroup

/-- The chain filtration induced by the enveloping-algebra coefficient. -/
def envelopingChainFiltration (n i : ℕ) : Submodule ℂ (Chains g U n) :=
  Submodule.span ℂ { z | ∃ (v : Fin n → g) (u : U), u ∈ pbwFiltration ℂ g i ∧
    z = exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u }

theorem envelopingChainFiltration_mono (n : ℕ) :
    Monotone (envelopingChainFiltration (g := g) n) := by
  intro i j hij
  apply Submodule.span_mono
  rintro _ ⟨v, u, hu, rfl⟩
  exact ⟨v, u, pbwFiltration_mono ℂ g hij hu, rfl⟩

theorem envelopingChainFiltration_tmul {n i : ℕ} (x : ⋀[ℂ]^n g) {u : U}
    (hu : u ∈ pbwFiltration ℂ g i) : x ⊗ₜ[ℂ] u ∈ envelopingChainFiltration n i := by
  let f := (TensorProduct.mk ℂ (⋀[ℂ]^n g) U).flip u
  have h : (⊤ : Submodule ℂ (⋀[ℂ]^n g)) ≤ (envelopingChainFiltration n i).comap f := by
    rw [← exteriorPower.ιMulti_span ℂ n g]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨v, u, hu, rfl⟩
  exact h Submodule.mem_top

theorem envelopingChainFiltration_exhaustive (n : ℕ) (z : Chains g U n) :
    ∃ i, z ∈ envelopingChainFiltration n i := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, (envelopingChainFiltration n 0).zero_mem⟩
  | tmul x u =>
    obtain ⟨i, hi⟩ := exists_mem_pbwFiltration ℂ g u
    exact ⟨i, envelopingChainFiltration_tmul x hi⟩
  | add x y hx hy =>
    obtain ⟨i, hx⟩ := hx
    obtain ⟨j, hy⟩ := hy
    exact ⟨max i j, (envelopingChainFiltration n (max i j)).add_mem
      (envelopingChainFiltration_mono n (le_max_left i j) hx)
      (envelopingChainFiltration_mono n (le_max_right i j) hy)⟩


private theorem actionDifferential_enveloping_mem {n i : ℕ} (v : Fin (n + 1) → g)
    {u : U} (hu : u ∈ pbwFiltration ℂ g i) :
    actionDifferential (dualCoefficientAction (E := Chains g U n) envelopingChainAction)
      (universalCochain n) v u ∈ envelopingChainFiltration n (i + 1) := by
  rw [actionDifferential_apply, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j _
  simp only [LinearMap.smul_apply, dualCoefficientAction_apply, cochainOfMap_apply,
    LinearMap.id_apply, envelopingChainAction_apply, TensorProduct.tmul_neg, neg_neg]
  exact (envelopingChainFiltration n (i + 1)).toAddSubgroup.zsmul_mem
    (Submodule.subset_span ⟨_, _, mul_mem_pbwFiltration ℂ g hu (ι_mem_pbwFiltration_one ℂ g (v j)), rfl⟩) _

/-- The bracket part of the boundary preserves the degree of the enveloping coefficient. -/
theorem bracketDifferential_enveloping_mem {n i : ℕ} (v : Fin (n + 2) → g)
    {u : U} (hu : u ∈ pbwFiltration ℂ g i) :
    bracketDifferential b (universalCochain (n + 1)) v u ∈ envelopingChainFiltration (n + 1) i := by
  rw [bracketDifferential_apply b (fun x y ↦ (lie_skew y x).symm)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, cochainOfMap_apply, LinearMap.id_apply]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  exact (envelopingChainFiltration (n + 1) i).toAddSubgroup.zsmul_mem
    (Submodule.subset_span ⟨_, _, hu, rfl⟩) _

/-- The enveloping boundary increases coefficient degree by at most one. -/
theorem envelopingBoundary_filtered (n i : ℕ) :
    envelopingChainFiltration (g := g) (n + 1) i ≤
      (envelopingChainFiltration n (i + 1)).comap (boundary envelopingChainAction b n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, u, hu, rfl⟩
  change boundary envelopingChainAction b n (exteriorPower.ιMulti ℂ (n + 1) v ⊗ₜ[ℂ] u) ∈
    envelopingChainFiltration n (i + 1)
  rw [boundary_apply]
  cases n with
  | zero => exact actionDifferential_enveloping_mem v hu
  | succ n =>
    change actionDifferential (dualCoefficientAction envelopingChainAction) (universalCochain (n + 1)) v u -
      bracketDifferential b (universalCochain (n + 1)) v u ∈ envelopingChainFiltration (n + 1) (i + 1)
    exact Submodule.sub_mem _ (actionDifferential_enveloping_mem v hu)
      (envelopingChainFiltration_mono (n + 1) (Nat.le_succ i) (bracketDifferential_enveloping_mem v hu))

variable (H : LieSubalgebra ℂ g)

local notation "R" => relativeChainRelations envelopingChainAction b H.toSubmodule

/-- The quotient filtration on the relative enveloping chains. -/
def relativeEnvelopingChainFiltration (n i : ℕ) :
    Submodule ℂ (RelativeChains envelopingChainAction b H.toSubmodule n) :=
  (envelopingChainFiltration n i).map ((R n).mkQ)

/-- The filtered degree bound descends to the relative boundary. -/
theorem relativeEnvelopingBoundary_filtered (n i : ℕ) :
    relativeEnvelopingChainFiltration H (n + 1) i ≤
      (relativeEnvelopingChainFiltration H n (i + 1)).comap
        (relativeBoundary envelopingChainAction b H.toSubmodule
          (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible
          (fun x y z ↦ leibniz_lie x y z) n) := by
  rw [relativeEnvelopingChainFiltration, Submodule.map_le_iff_le_comap]
  intro v hv
  change (R n).mkQ (boundary envelopingChainAction b n v) ∈ relativeEnvelopingChainFiltration H n (i + 1)
  exact Submodule.mem_map_of_mem (envelopingBoundary_filtered n i hv)

theorem relativeEnvelopingChainFiltration_mono (n : ℕ) :
    Monotone (relativeEnvelopingChainFiltration H n) :=
  fun _ _ hij ↦ Submodule.map_mono (envelopingChainFiltration_mono n hij)

theorem relativeEnvelopingChainFiltration_exhaustive (n : ℕ)
    (z : RelativeChains envelopingChainAction b H.toSubmodule n) :
    ∃ i, z ∈ relativeEnvelopingChainFiltration H n i := by
  obtain ⟨v, rfl⟩ := (R n).mkQ_surjective z
  obtain ⟨i, hi⟩ := envelopingChainFiltration_exhaustive n v
  exact ⟨i, Submodule.mem_map_of_mem hi⟩

/-- Total filtration degree is coefficient degree plus exterior degree. -/
def totalRelativeEnvelopingFiltration (n p : ℕ) :
    Submodule ℂ (RelativeChains envelopingChainAction b H.toSubmodule n) :=
  if n ≤ p then relativeEnvelopingChainFiltration H n (p - n) else ⊥

theorem totalRelativeEnvelopingFiltration_mono (n : ℕ) :
    Monotone (totalRelativeEnvelopingFiltration H n) := by
  intro p q hpq
  by_cases hp : n ≤ p
  · simp only [totalRelativeEnvelopingFiltration, if_pos hp, if_pos (hp.trans hpq)]
    exact relativeEnvelopingChainFiltration_mono H n (Nat.sub_le_sub_right hpq n)
  · simp only [totalRelativeEnvelopingFiltration, if_neg hp, bot_le]

theorem totalRelativeEnvelopingFiltration_exhaustive (n : ℕ)
    (z : RelativeChains envelopingChainAction b H.toSubmodule n) :
    ∃ p, z ∈ totalRelativeEnvelopingFiltration H n p := by
  obtain ⟨i, hi⟩ := relativeEnvelopingChainFiltration_exhaustive H n z
  refine ⟨i + n, ?_⟩
  simpa only [totalRelativeEnvelopingFiltration, if_pos (by omega : n ≤ i + n),
    Nat.add_sub_cancel_right] using hi

/-- The relative boundary is filtered for total degree. -/
theorem totalRelativeEnvelopingBoundary_filtered (n p : ℕ) :
    totalRelativeEnvelopingFiltration H (n + 1) p ≤
      (totalRelativeEnvelopingFiltration H n p).comap
        (relativeBoundary envelopingChainAction b H.toSubmodule
          (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible
          (fun x y z ↦ leibniz_lie x y z) n) := by
  by_cases hp : n + 1 ≤ p
  · have hn : n ≤ p := by omega
    have he : p - n = p - (n + 1) + 1 := by omega
    simp only [totalRelativeEnvelopingFiltration, if_pos hp, if_pos hn, he]
    exact relativeEnvelopingBoundary_filtered H n (p - (n + 1))
  · simp only [totalRelativeEnvelopingFiltration, if_neg hp, bot_le]

end ClassicalFPP.LieCochain
