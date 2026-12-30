import ClassicalFPP.SectionSixLeviRestriction
import ClassicalFPP.ActionCoinvariantDual
import Mathlib.LinearAlgebra.Projection

noncomputable section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule
open ClassicalFPP.LieCochain

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- Modulo the actual action relations, the nilradical span is already
spanned by the original generating subspace. -/
theorem lieSpan_le_sup_actionCoinvariantRelations (n : LieSubalgebra ℂ L) (U : Submodule ℂ V) :
    (LieSubmodule.lieSpan ℂ n (U : Set V)).toSubmodule ≤
      U ⊔ actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap) := by
  let R := actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)
  let S : LieSubmodule ℂ n V :=
    { U ⊔ R with
      lie_mem := by
        intro X v _
        exact (show R ≤ U ⊔ R from le_sup_right)
          ((le_iSup (fun Y : n ↦ LinearMap.range (LieModule.toEnd ℂ L V (Y : L))) X) ⟨v, rfl⟩) }
  exact show LieSubmodule.lieSpan ℂ n (U : Set V) ≤ S from
    LieSubmodule.lieSpan_le.mpr (fun _ hv ↦ (show U ≤ S.toSubmodule from le_sup_left) hv)

/-- Negative grading directions send the actual action relations strictly
below the maximal eigenvalue. -/
theorem negative_actionCoinvariantRelations_le_lower
    (n : LieSubalgebra ℂ L) (H : L) {J : Type*} (α : J → ℂ)
    (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ)
    (hdiag : (⨆ t : ℂ, (LieModule.toEnd ℂ L V H).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L V H).eigenspace t = ⊥) :
    actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap) ≤
      ⨆ t ∈ {t : ℂ | t.re < z.re}, (LieModule.toEnd ℂ L V H).eigenspace t := by
  let T := LieModule.toEnd ℂ L V H
  let Q := ⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t
  apply iSup_le
  intro X v hv
  obtain ⟨w, rfl⟩ := hv
  have hle : (⨆ t : ℂ, T.eigenspace t) ≤ Q.comap (LieModule.toEnd ℂ L V (X : L)) := by
    refine iSup_le fun t u hu ↦ ?_
    change ⁅(X : L), u⁆ ∈ Q
    by_cases ht : t.re ≤ z.re
    · let f : L →ₗ[ℂ] V :=
        { toFun Y := ⁅Y, u⁆
          map_add' Y Z := add_lie Y Z u
          map_smul' c Y := smul_lie c Y u }
      have hnu : n.toSubmodule ≤ Q.comap f := hn.trans (iSup_le fun j Y hY ↦ by
        have hYH := Module.End.mem_eigenspace_iff.mp hY
        have huH := Module.End.mem_eigenspace_iff.mp hu
        change ⁅H, Y⁆ = (-α j) • Y at hYH
        change ⁅H, u⁆ = t • u at huH
        have he : ⁅Y, u⁆ ∈ T.eigenspace (t - α j) := by
          apply Module.End.mem_eigenspace_iff.mpr
          change ⁅H, ⁅Y, u⁆⁆ = (t - α j) • ⁅Y, u⁆
          rw [leibniz_lie, hYH, huH, smul_lie, lie_smul]
          module
        have hlt : (t - α j).re < z.re := by rw [Complex.sub_re]; linarith [hpos j]
        exact Submodule.mem_iSup_of_mem (t - α j) (Submodule.mem_iSup_of_mem hlt he))
      exact hnu X.property
    · have hz := hmax t (lt_of_not_ge ht)
      have hu0 : u = 0 := by simpa only [T, hz, Submodule.mem_bot] using hu
      simpa only [hu0, lie_zero] using Q.zero_mem
  rw [hdiag] at hle
  exact hle (show w ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)

/-- In an irreducible module, a nonzero maximal grading eigenspace is a
complement to the ORIGINAL nilradical action relations. -/
theorem isCompl_maximalEigenspace_actionCoinvariantRelations [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ)
    (hdiag : (⨆ t : ℂ, (LieModule.toEnd ℂ L V H).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L V H).eigenspace t = ⊥)
    (hne : (LieModule.toEnd ℂ L V H).eigenspace z ≠ ⊥)
    (hb : ∀ Y ∈ b, ∀ w ∈ (LieModule.toEnd ℂ L V H).eigenspace z,
      ⁅Y, w⁆ ∈ (LieModule.toEnd ℂ L V H).eigenspace z) :
    IsCompl ((LieModule.toEnd ℂ L V H).eigenspace z)
      (actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)) := by
  let T := LieModule.toEnd ℂ L V H
  let E := T.eigenspace z
  let Q := ⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t
  have hR := negative_actionCoinvariantRelations_le_lower n H α hpos hn z hdiag hmax
  have hd : Disjoint E Q := T.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  refine ⟨hd.mono_right hR, ?_⟩
  apply codisjoint_iff.mpr
  let N := LieSubmodule.lieSpan ℂ L (E : Set V)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hN : N ≠ ⊥ := by
    intro h
    have huN : u ∈ N := LieSubmodule.subset_lieSpan hu
    rw [h] at huN
    exact hu0 huN
  have htop : N = ⊤ := (eq_bot_or_eq_top N).resolve_left hN
  have hle := (SectionSix.lieSpan_le_complementary_span n b hspan E hb).trans
    (lieSpan_le_sup_actionCoinvariantRelations n E)
  change N.toSubmodule ≤ _ at hle
  rw [htop, LieSubmodule.top_toSubmodule] at hle
  exact top_unique hle

/-- The ORIGINAL negative-nilradical quotient is nonzero and irreducible
under the degree-zero Levi action, expressed through its canonical quotient map. -/
theorem actionCoinvariants_irreducible_of_maximalEigenspace [LieModule.IsIrreducible ℂ L V]
    (n b l : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J P : Type*} (α : J → ℂ) (β : P → ℂ)
    (hneg : ∀ j, 0 < (α j).re) (hpos : ∀ p, 0 < (β p).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (hb : b.toSubmodule ≤ l.toSubmodule ⊔ ⨆ p, (LieModule.toEnd ℂ L L H).eigenspace (β p))
    (hzero : ∀ X ∈ l, ⁅H, X⁆ = 0) (z : ℂ)
    (hdiag : (⨆ t : ℂ, (LieModule.toEnd ℂ L V H).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L V H).eigenspace t = ⊥)
    (hne : (LieModule.toEnd ℂ L V H).eigenspace z ≠ ⊥) :
    Nontrivial (ActionCoinvariants ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)) ∧
      ∀ U : Submodule ℂ (ActionCoinvariants ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)),
        (∀ (X : L), X ∈ l → ∀ v : V,
          (actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)).mkQ v ∈ U →
          (actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)).mkQ ⁅X, v⁆ ∈ U) →
        U = ⊥ ∨ U = ⊤ := by
  let E := SectionSix.gradingEigenspace (V := V) l H z hzero
  let R := actionCoinvariantRelations ((LieModule.toEnd ℂ L V).toLinearMap.comp n.incl.toLinearMap)
  have hbE : ∀ Y ∈ b, ∀ w ∈ (LieModule.toEnd ℂ L V H).eigenspace z,
      ⁅Y, w⁆ ∈ (LieModule.toEnd ℂ L V H).eigenspace z := by
    intro Y hY w hw
    obtain ⟨Yzero, hYzero, Ypos, hYpos, hsum⟩ := Submodule.mem_sup.mp (hb hY)
    rw [← hsum, add_lie,
      SectionSix.positive_grading_annihilates_maximal_eigenspace H β hpos z hmax Ypos hYpos w hw,
      add_zero]
    exact E.lie_mem (x := (⟨Yzero, hYzero⟩ : l)) hw
  have hcompl : IsCompl R E.toSubmodule :=
    (isCompl_maximalEigenspace_actionCoinvariantRelations n b hspan H α hneg hn z hdiag hmax hne hbE).symm
  let e : E ≃ₗ[ℂ] (V ⧸ R) := (R.quotientEquivOfIsCompl E.toSubmodule hcompl).symm
  letI : LieModule.IsIrreducible ℂ l E :=
    SectionSix.maximal_eigenspace_levi_irreducible n b l hspan H α β hneg hpos hn hb hzero z hmax hne
  letI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hnQ : Nontrivial (V ⧸ R) := e.toEquiv.nontrivial_congr.mp inferInstance
  refine ⟨hnQ, ?_⟩
  intro U hU
  let S : LieSubmodule ℂ l E :=
    { U.comap e.toLinearMap with
      lie_mem := by
        intro X w hw
        change R.mkQ ⁅(X : L), (w : V)⁆ ∈ U
        exact hU X X.property w hw }
  rcases eq_bot_or_eq_top S with hS | hS
  · left
    apply bot_unique
    intro q hq
    obtain ⟨w, rfl⟩ := e.surjective q
    have hw : w ∈ S := hq
    rw [hS] at hw
    have hw0 : w = 0 := hw
    change e w = 0
    simp only [hw0, map_zero]
  · right
    apply top_unique
    intro q _
    obtain ⟨w, rfl⟩ := e.surjective q
    have hw : w ∈ S := by rw [hS]; exact LieSubmodule.mem_top w
    exact hw

end ClassicalFPP

