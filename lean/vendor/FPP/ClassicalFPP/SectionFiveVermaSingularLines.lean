import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSingularVectors

/-! Simple-root powers of a highest vector span Borel-stable lines. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]
  [SMulCommClass (UniversalEnvelopingAlgebra ℂ g) ℂ V]

theorem highest_line_borel_stable
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (χ : Module.Dual ℂ h) (v : V)
    (hHv : ∀ Y : h, ι (Y : g) • v = χ Y • v)
    (hPv : ∀ X : positiveRootSubalgebra h H, ι (X : g) • v = 0)
    (X : nonnegativeRootSubalgebra h H) : ∃ c : ℂ, ι (X : g) • v = c • v := by
  have hr (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hn
    let β : LieModule.Weight ℂ h g := ⟨a, ha⟩
    have hβ : β.IsNonZero := fun hz ↦ hn (DFunLike.coe_injective hz)
    exact hreg ⟨β, by simpa [LieSubalgebra.root] using hβ⟩ he
  have hsum := nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hr
  have hx : (X : g) ∈ h.toSubmodule ⊔ (positiveRootSubalgebra h H).toSubmodule :=
    hsum ▸ X.property
  obtain ⟨Y, hY, A, hA, he⟩ := Submodule.mem_sup.mp hx
  refine ⟨χ ⟨Y, hY⟩, ?_⟩
  rw [← he, map_add, add_smul, hHv ⟨Y, hY⟩, hPv ⟨A, hA⟩, add_zero]

theorem simpleRoot_power_borel_stable
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ β : h.root, (β.1 H).re ≠ 0)
    (α : h.root) (hpos : 0 < (α.1 H).re)
    (hsimple : ∀ β γ : h.root, 0 < (β.1 H).re → 0 < (γ.1 H).re →
      (α.1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h))
    (χ : Module.Dual ℂ h) (m : ℕ) (hm : χ (IsKilling.coroot α.1) = (m : ℂ))
    (v : V) (hHv : ∀ Y : h, ι (Y : g) • v = χ Y • v)
    (hPv : ∀ X : positiveRootSubalgebra h H, ι (X : g) • v = 0)
    (F : g) (hFr : F ∈ rootSpace h (-(α.1 : h → ℂ)))
    (X : nonnegativeRootSubalgebra h H) :
    ∃ c : ℂ, ι (X : g) • ((ι F) ^ (m + 1) • v) = c • ((ι F) ^ (m + 1) • v) := by
  obtain ⟨F₀, hF₀, hF₀r, hP, hH⟩ :=
    exists_simpleRoot_singular_weight h H hreg α hpos hsimple χ m hm v hHv hPv
  obtain ⟨a, ha⟩ : ∃ a : ℂ, F = a • (F₀ : g) := by
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' ⟨(F₀ : g), hF₀r⟩
      (by simpa using hF₀)).mp
      (IsKilling.finrank_rootSpace_eq_one (-α.1) (by simpa using h.isNonZero_coe_root α))
      ⟨F, hFr⟩
    exact ⟨a, by simpa using ha.symm⟩
  have hw : (ι F) ^ (m + 1) • v = a ^ (m + 1) • ((ι (F₀ : g)) ^ (m + 1) • v) := by
    rw [ha, map_smul, smul_pow, smul_assoc]
  obtain ⟨c, hc⟩ := highest_line_borel_stable h H hreg
    (χ - ((m : ℂ) + 1) • (α.1 : Module.Dual ℂ h)) _ hH hP X
  refine ⟨c, ?_⟩
  rw [hw, smul_comm (ι (X : g)), hc, smul_comm]

end ClassicalFPP.SectionFive
