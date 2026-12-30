import Upq.Aq.FrameAction

/-! # Opposite roots and grading element of a block parabolic -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
namespace Parabolic
variable (P : Parabolic G J)

abbrev opposite := P.layout.blocks G (· > ·) (fun h k ↦ gt_trans h k)

theorem opposite_iff (x : G.g) : x ∈ P.opposite ↔
    P.layout.supported (· > ·) (G.coords.lie x) := Iff.rfl

theorem isCompl : IsCompl P.N.parabolic.toSubmodule P.opposite.toSubmodule := by
  exact (Central.complementary G.coords.lie (fun i j ↦ P.layout.block j < P.layout.block i)
    (u := P.opposite.toSubmodule) (v := P.N.parabolic.toSubmodule)
    P.opposite_iff P.parabolic_entries).symm

private def reverseRoot : Central.Slots (fun i j ↦ P.layout.block j < P.layout.block i) ≃ P.roots :=
  ⟨fun a ↦ ⟨a.val.swap,a.property⟩,fun a ↦ ⟨a.val.swap,a.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

def oppositeBasis : Module.Basis P.roots ℂ P.opposite.toSubmodule :=
  (Central.basis G.coords.lie (fun i j ↦ P.layout.block j < P.layout.block i)
    _ P.opposite_iff).reindex P.reverseRoot

theorem oppositeBasis_eq (a : P.roots) :
    G.coords.lie (P.oppositeBasis a).val = Matrix.single a.val.2 a.val.1 1 := by
  rw [oppositeBasis, Module.Basis.reindex_apply]
  exact Central.unit G.coords.lie (fun i j ↦ P.layout.block j < P.layout.block i)
    P.opposite.toSubmodule P.opposite_iff (P.reverseRoot.symm a)

/-! ## The central grading and the normalized Levi action -/

theorem levi_le : P.levi ≤ P.N.parabolic := by
  intro x h
  exact (P.parabolic_entries _).mpr fun i j hij ↦ (P.levi_entries _).mp h i j hij.ne'

abbrev into := LieSubalgebra.inclusion P.levi_le

theorem project_into (x : P.levi) : P.N.projection (P.into x) = x := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (P.N.projection (P.into x)).val = G.coords.lie x.val
  ext i j
  rw [P.projection_entries]
  split
  · rfl
  exact ((P.levi_entries _).mp x.property _ _ ‹_›).symm

theorem det_project (x : P.N.parabolic) :
    P.N.determinant.differential (P.into (P.N.projection x)) =
      P.N.determinant.differential x := by
  rw [P.determinant,P.determinant]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change _ * G.coords.lie (P.N.projection x).val a a = _
  rw [P.projection_entries,if_pos rfl]

theorem normalized_project (Z : Representations.{0} P.pair) (x : P.N.parabolic)
    (v : Z.V) :
    (P.N.normalizedInflationFunctor.obj Z).action (P.into (P.N.projection x)) v =
      (P.N.normalizedInflationFunctor.obj Z).action x v := by
  simp only [P.N.normalized_action_trace,← P.N.determinant_apply,P.project_into,P.det_project]
  rfl

abbrev normalized (Z : Representations.{0} P.pair) : P.levi →ₗ⁅ℂ⁆ Module.End ℂ Z.V :=
  (P.N.normalizedInflationFunctor.obj Z).action.comp P.into

theorem normalized_apply (Z : Representations.{0} P.pair) (x : P.levi) (v : Z.V) :
    P.normalized Z x v = Z.action x v + P.N.determinant.differential (P.into x) • v := by
  change (P.N.normalizedInflationFunctor.obj Z).action (P.into x) v = _
  rw [P.N.normalized_action_trace,P.project_into,P.N.determinant_apply]

def heights (i : Fin (p+q)) : ℂ := 1 - (P.layout.block i).val

def lieDiagonal (t : Fin (p+q) → ℂ) : P.levi :=
  ⟨G.coords.lie.symm (Matrix.diagonal t),by
    rw [P.levi_entries,G.coords.lie.apply_symm_apply]
    exact fun _ _ h ↦ Matrix.diagonal_apply_ne _ (fun he ↦ h (congrArg P.layout.block he))⟩

abbrev grading := P.lieDiagonal P.heights

theorem grading_eq : G.coords.lie P.grading.val = Matrix.diagonal P.heights :=
  G.coords.lie.apply_symm_apply _

def rootGrade (a : P.roots) : ℂ := P.heights a.val.2 - P.heights a.val.1

theorem integral_bound (i : P.roots) : (P.rootGrade i).re ≤ -1 := by
  have h : (P.layout.block i.val.1).val + 1 ≤ (P.layout.block i.val.2).val := i.property
  have h' : ((P.layout.block i.val.1).val : ℝ) + 1 ≤ (P.layout.block i.val.2).val := by
    exact_mod_cast h
  simp only [rootGrade,heights,Complex.sub_re,Complex.one_re,Complex.natCast_re]
  linarith

theorem rootGrade_neg (a : P.roots) : (P.rootGrade a).re < 0 :=
  (P.integral_bound a).trans_lt (by norm_num)

theorem oppositeWeight (a : P.roots) :
    ⁅P.grading.val,(P.oppositeBasis a).val⁆ = P.rootGrade a • (P.oppositeBasis a).val := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie ⁅_,_⁆ = G.coords.lie (_ • _)
  rw [G.coords.lie.map_lie,map_smul,P.grading_eq,P.oppositeBasis_eq,
    Langlands.RealCoveringGroups.matrixDiagonal_lie_single]
  rfl

end Parabolic
end Upq.Aq

end
