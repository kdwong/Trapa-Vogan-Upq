import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaSingularLines
import ClassicalFPP.SectionFiveVermaPresentation
import ClassicalFPP.SectionFiveInducedLine
import Mathlib.LinearAlgebra.RootSystem.Base

/-! Simple-root-power relations and the corresponding actual Verma quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem induced_simpleRoot_power_borel_stable
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
    (χ : Module.Dual ℂ h) (m : base.support → ℕ)
    (hm : ∀ i, χ (IsKilling.coroot i.val.val) = (m i : ℂ))
    (b : LieSubalgebra ℂ g) (hb : h ≤ b) (hp : positiveRootSubalgebra h H ≤ b)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (hdp : ∀ X : positiveRootSubalgebra h H,
      d ((positiveRootSubalgebra h H).inclusion hp X) 1 = 0)
    (F : base.support → g) (hF : ∀ i, F i ∈ rootSpace h (-(i.val.val : h → ℂ))) :
    ∀ (i : base.support) (X : nonnegativeRootSubalgebra h H), ∃ c : ℂ,
      ι (X : g) • ((ι (F i)) ^ (m i + 1) • compactLieInducedGenerator b d 1) =
        c • ((ι (F i)) ^ (m i + 1) • compactLieInducedGenerator b d 1) := by
  let v := compactLieInducedGenerator b d 1
  have hHv (Y : h) : ι (Y : g) • v = χ Y • v := by
    have he := induced_generator_action b d (h.inclusion hb Y)
    change ι (Y : g) • v = d (h.inclusion hb Y) 1 • v at he
    rw [hd] at he
    exact he
  have hPv (X : positiveRootSubalgebra h H) : ι (X : g) • v = 0 := by
    have he := induced_generator_action b d ((positiveRootSubalgebra h H).inclusion hp X)
    change ι (X : g) • v = d ((positiveRootSubalgebra h H).inclusion hp X) 1 • v at he
    rw [hdp X, zero_smul] at he
    exact he
  intro i X
  apply simpleRoot_power_borel_stable h H hreg i.val
    ((hbase i.val).mp (base.isPos_of_mem_support i.property)) ?_ χ (m i) (hm i) v hHv hPv _ (hF i) X
  intro β γ hβ hγ he
  have hh := base.height_add he
  rw [base.height_one_of_mem_support i.property] at hh
  have hpβ : 0 < base.height β := (hbase β).mpr hβ
  have hpγ : 0 < base.height γ := (hbase γ).mpr hγ
  omega

theorem exists_induced_power_quotient_equiv
    (b p : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) {S : Type*} (F : S → p) (m : S → ℕ)
    (hw : ∀ s (X : b), ∃ c : ℂ,
      ι (X : g) • ((ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1) =
        c • ((ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1)) :
    let rel (s : S) := (UniversalEnvelopingAlgebra.ι ℂ (F s)) ^ (m s + 1)
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ p) (Set.range rel)
    let N := Submodule.span U (Set.range fun s ↦ (ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1)
    ∃ E : UniversalEnvelopingAlgebra ℂ p ≃ₗ[ℂ] compactLieInducedModule b d,
      (∀ u, E u = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u • compactLieInducedGenerator b d 1) ∧
      ∃ q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] (compactLieInducedModule b d ⧸ N),
        (∀ u, q (J.mkQ u) = N.mkQ (E u)) ∧
        ∀ a x, q (a • x) = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • q x := by
  intro rel J N
  obtain ⟨E, hE⟩ := exists_enveloping_induced_equiv b p hc d
  have hEr (s : S) : E (rel s) = (ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1 := by
    simp only [hE, rel, map_pow, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
  exact ⟨E, hE, exists_pbw_relation_quotient_equiv_of_image b p hc d E hE rel _ hEr hw⟩

theorem exists_verma_root_power_quotient_equiv
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
    (χ : Module.Dual ℂ h) (m : base.support → ℕ)
    (hm : ∀ i, χ (IsKilling.coroot i.val.val) = (m i : ℂ))
    (hb : h ≤ nonnegativeRootSubalgebra h H)
    (hp : positiveRootSubalgebra h H ≤ nonnegativeRootSubalgebra h H)
    (d : nonnegativeRootSubalgebra h H →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (hdp : ∀ X : positiveRootSubalgebra h H,
      d ((positiveRootSubalgebra h H).inclusion hp X) 1 = 0)
    (F : base.support → positiveRootSubalgebra h (-H))
    (hF : ∀ i, (F i : g) ∈ rootSpace h (-(i.val.val : h → ℂ))) :
    let p := positiveRootSubalgebra h (-H)
    let v := compactLieInducedGenerator (nonnegativeRootSubalgebra h H) d 1
    let rel (i : base.support) := (UniversalEnvelopingAlgebra.ι ℂ (F i)) ^ (m i + 1)
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ p) (Set.range rel)
    let N := Submodule.span U (Set.range fun i ↦ (ι (F i : g)) ^ (m i + 1) • v)
    ∃ E : UniversalEnvelopingAlgebra ℂ p ≃ₗ[ℂ]
        compactLieInducedModule (nonnegativeRootSubalgebra h H) d,
      (∀ u, E u = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u • v) ∧
      ∃ q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ]
          (compactLieInducedModule (nonnegativeRootSubalgebra h H) d ⧸ N),
        (∀ u, q (J.mkQ u) = N.mkQ (E u)) ∧
        ∀ a x, q (a • x) = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • q x := by
  intro p v rel J N
  have hc : IsCompl p.toSubmodule (nonnegativeRootSubalgebra h H).toSubmodule := by
    simpa only [p, neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  exact exists_induced_power_quotient_equiv _ p hc d F m
    (induced_simpleRoot_power_borel_stable h H hreg base hbase χ m hm _ hb hp d hd hdp
      (fun i ↦ (F i : g)) hF)

end ClassicalFPP.SectionFive
