import AlgebraicFPP.UnitarySplitCompact
import AlgebraicFPP.UnitarySplitDecomposition

/-! The compact sum and intersection for the actual Lie inclusion. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

theorem split_levi_iff (x : g) :
    x ∈ Q.levi ↔ ∀ i j, (Q.order i).1 ≠ (Q.order j).1 → Q.splitCoordinates x i j = 0 :=
  (Q.levi_entries x).trans (Q.split_support (fun k l ↦ k ≠ l) x)

/-- The complex Lie algebra of the Levi is the sum of the image
of the chosen Borel and the complexified compact Lie algebra. -/
theorem borel_compact_span :
    (LieSubalgebra.inclusion Q.borel_le).range.toSubmodule ⊔
      Q.leviPair.inclusion.range.toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  obtain ⟨Y,hc,hY,hU⟩ := d.split_triangular_compact Q.order (Q.splitCoordinates X.val)
    ((Q.split_levi_iff X.val).mp X.property)
  let y := Q.splitCoordinates.symm Y
  have he : Q.splitCoordinates y = Y := Q.splitCoordinates.apply_symm_apply _
  have hy : y ∈ Q.levi := (Q.split_levi_iff _).mpr (by rw [he]; exact hY)
  have hm : X.val - y ∈ Q.borel := by
    refine (Q.borel_entries _).mpr ⟨Q.levi.sub_mem X.property hy,?_⟩
    intro i j h
    change Q.splitCoordinates (X.val - y) i j = 0
    rw [map_sub,he]
    exact hU i j h
  let K : Q.levi := ⟨y,hy⟩
  have hk : ∃ D, Q.leviPair.inclusion D = K :=
    (Q.compact_split_iff K).mpr (by
      change d.splitGram Q.order * Q.splitCoordinates y * d.splitGram Q.order =
        Q.splitCoordinates y
      rw [he]
      exact hc)
  exact Submodule.mem_sup.mpr
    ⟨X-K,⟨⟨X.val-y,hm⟩,rfl⟩,K,hk,sub_add_cancel X K⟩

/-- Every compact element of the Borel is diagonal and the
paired entries agree. -/
theorem compact_borel_entries (X : Q.borel) (T : AlgebraicGroupLieAlgebra ℂ B)
    (h : LieSubalgebra.inclusion Q.borel_le X = Q.leviPair.inclusion T) :
    Q.splitCoordinates X.val = diagonal (diag (Q.splitCoordinates X.val)) ∧
      ∀ i, diag (Q.splitCoordinates X.val) (unitarySplitReflection Q.order i) =
        diag (Q.splitCoordinates X.val) i := by
  have hc : d.splitGram Q.order * Q.splitCoordinates X.val * d.splitGram Q.order =
      Q.splitCoordinates X.val :=
    (Q.compact_split_iff (LieSubalgebra.inclusion Q.borel_le X)).mp ⟨T,h.symm⟩
  have hb := (Q.borel_entries _).mp X.property
  refine ⟨d.compact_upper_diagonal Q.order _ ((Q.split_levi_iff _).mp hb.1) hb.2 hc,?_⟩
  intro i
  exact (d.splitGram_diagonal Q.order (Q.splitCoordinates X.val) i).symm.trans
    (congrArg (fun a : M ↦ a i i) hc)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
