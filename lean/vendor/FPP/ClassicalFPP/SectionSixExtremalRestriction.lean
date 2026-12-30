import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightLowering

/-! Irreducibility of an extremal grading eigenspace under the
nonnegative part of a triangular decomposition. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

theorem lieSpan_le_complementary_span
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (U : Submodule ℂ V) (hbU : ∀ Y ∈ b, ∀ w ∈ U, ⁅Y, w⁆ ∈ U) :
    (LieSubmodule.lieSpan ℂ L (U : Set V)).toSubmodule ≤
      (LieSubmodule.lieSpan ℂ n (U : Set V)).toSubmodule := by
  let W := LieSubmodule.lieSpan ℂ n (U : Set V)
  have hUW : U ≤ W.toSubmodule := fun w hw ↦ LieSubmodule.subset_lieSpan hw
  have hbW (w : V) (hw : w ∈ W) : ∀ Y ∈ b, ⁅Y, w⁆ ∈ W := by
    induction hw using LieSubmodule.lieSpan_induction with
    | mem w hw => exact fun Y hY ↦ hUW (hbU Y hY w hw)
    | zero =>
      intro Y _
      rw [lie_zero]
      exact W.zero_mem
    | add x y hx hy ihx ihy =>
      intro Y hY
      rw [lie_add]
      exact W.add_mem (ihx Y hY) (ihy Y hY)
    | smul c x hx ih =>
      intro Y hY
      rw [lie_smul]
      exact W.smul_mem c (ih Y hY)
    | lie X w hw ih =>
      intro Y hY
      have hbr : ⁅Y, (X : L)⁆ ∈ n.toSubmodule ⊔ b.toSubmodule := by
        rw [hspan]
        exact Submodule.mem_top
      obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hbr
      change ⁅Y, ⁅(X : L), w⁆⁆ ∈ W
      rw [leibniz_lie, ← hAB, add_lie]
      exact W.add_mem
        (W.add_mem (W.lie_mem (x := (⟨A, hA⟩ : n)) hw) (ih B hB))
        (W.lie_mem (x := X) (ih Y hY))
  let N : LieSubmodule ℂ L V :=
    { W.toSubmodule with
      lie_mem := by
        intro X w hw
        have hX : X ∈ n.toSubmodule ⊔ b.toSubmodule := by
          rw [hspan]
          exact Submodule.mem_top
        obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hX
        rw [← hAB, add_lie]
        exact W.add_mem (W.lie_mem (x := (⟨A, hA⟩ : n)) hw) (hbW w hw B hB) }
  exact show LieSubmodule.lieSpan ℂ L (U : Set V) ≤ N from
    LieSubmodule.lieSpan_le.mpr hUW

theorem negative_span_le_initial_sup_lower
    (n : LieSubalgebra ℂ L) (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (U : Submodule ℂ V) (hU : U ≤ (LieModule.toEnd ℂ L V H).eigenspace z) :
    (LieSubmodule.lieSpan ℂ n (U : Set V)).toSubmodule ≤
      U ⊔ ⨆ t ∈ {t : ℂ | t.re < z.re}, (LieModule.toEnd ℂ L V H).eigenspace t := by
  let T := LieModule.toEnd ℂ L V H
  let Q := ⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t
  let S := U ⊔ Q
  have hbr (j : J) (X : L) (hX : X ∈ (LieModule.toEnd ℂ L L H).eigenspace (-α j))
      (t : ℂ) (w : V) (hw : w ∈ T.eigenspace t) : ⁅X, w⁆ ∈ T.eigenspace (t - α j) := by
    have hx := Module.End.mem_eigenspace_iff.mp hX
    have hy := Module.End.mem_eigenspace_iff.mp hw
    change ⁅H, X⁆ = (-α j) • X at hx
    change ⁅H, w⁆ = t • w at hy
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅X, w⁆⁆ = (t - α j) • ⁅X, w⁆
    rw [leibniz_lie, hx, hy, smul_lie, lie_smul]
    module
  have hdown (j : J) (X : L) (hX : X ∈ (LieModule.toEnd ℂ L L H).eigenspace (-α j))
      (t : ℂ) (ht : t.re ≤ z.re) : T.eigenspace t ≤ Q.comap (LieModule.toEnd ℂ L V X) := by
    intro w hw
    have hlt : (t - α j).re < z.re := by rw [Complex.sub_re]; linarith [hpos j]
    exact Submodule.mem_iSup_of_mem (t - α j)
      (Submodule.mem_iSup_of_mem hlt (hbr j X hX t w hw))
  have hS (X : L) (hX : X ∈ n) : S ≤ S.comap (LieModule.toEnd ℂ L V X) := by
    let A : Submodule ℂ L :=
      { carrier := {Y | S ≤ S.comap (LieModule.toEnd ℂ L V Y)}
        zero_mem' := by
          intro w _
          change (LieModule.toEnd ℂ L V (0 : L)) w ∈ S
          rw [map_zero, LinearMap.zero_apply]
          exact S.zero_mem
        add_mem' := by
          intro Y Z hY hZ w hw
          change ⁅Y + Z, w⁆ ∈ S
          rw [add_lie]
          exact S.add_mem (hY hw) (hZ hw)
        smul_mem' := by
          intro c Y hY w hw
          change ⁅c • Y, w⁆ ∈ S
          rw [smul_lie]
          exact S.smul_mem c (hY hw) }
    have hnA : n.toSubmodule ≤ A := hn.trans (iSup_le fun j Y hY ↦ by
      change S ≤ S.comap (LieModule.toEnd ℂ L V Y)
      apply sup_le
      · exact hU.trans ((hdown j Y hY z le_rfl).trans (Submodule.comap_mono le_sup_right))
      · exact iSup_le (fun t ↦ iSup_le fun ht ↦
          (hdown j Y hY t (le_of_lt ht)).trans (Submodule.comap_mono le_sup_right)))
    exact hnA hX
  let S' : LieSubmodule ℂ n V := { S with lie_mem := fun {X w} hw ↦ hS X X.property hw }
  exact show LieSubmodule.lieSpan ℂ n (U : Set V) ≤ S' from
    LieSubmodule.lieSpan_le.mpr (show U ≤ S from le_sup_left)

/-- Every nonzero invariant subspace of an extremal eigenspace is the
whole eigenspace. The complementary directions strictly lower the grading. -/
theorem invariant_subspace_eq_extremal_eigenspace [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (U : Submodule ℂ V) (hne : U ≠ ⊥)
    (hU : U ≤ (LieModule.toEnd ℂ L V H).eigenspace z)
    (hbU : ∀ Y ∈ b, ∀ w ∈ U, ⁅Y, w⁆ ∈ U) :
    U = (LieModule.toEnd ℂ L V H).eigenspace z := by
  let T := LieModule.toEnd ℂ L V H
  let Q := ⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t
  let N := LieSubmodule.lieSpan ℂ L (U : Set V)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hN : N ≠ ⊥ := by
    intro he
    have hm : u ∈ N := LieSubmodule.subset_lieSpan hu
    rw [he] at hm
    exact hu0 hm
  have htop : N = ⊤ := (eq_bot_or_eq_top N).resolve_left hN
  have hS : N.toSubmodule ≤ U ⊔ Q :=
    (lieSpan_le_complementary_span n b hspan U hbU).trans
      (negative_span_le_initial_sup_lower n H α hpos hn z U hU)
  rw [htop, LieSubmodule.top_toSubmodule] at hS
  have hd : Disjoint (T.eigenspace z) Q := T.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  apply le_antisymm hU
  intro w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
    (hS (show w ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
  have hey : y ∈ T.eigenspace z := by simpa using (T.eigenspace z).sub_mem hw (hU hx)
  have hy0 : y = 0 := Submodule.disjoint_def.mp hd y hey hy
  simpa only [hy0, add_zero] using hx

end ClassicalFPP.SectionSix
