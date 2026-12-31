import Upq.Aq.CoinductionTensor
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # The nilradical acts properly on every nonzero finite-dimensional module -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
open UnitaryMatrixCoordinates.BlockInductionCoordinates.RelativeCoordinates (relative_kernel_iff)
attribute [local instance 100] LieRing.ofAssociativeRing

def nilInclusion : P.N.radical.V →ₗ[ℂ] P.N.parabolic :=
  P.N.radicalEmbedding.codRestrict P.N.parabolic.toSubmodule (by
    intro v
    rw [LieSubalgebra.mem_toSubmodule,P.parabolic_entries]
    exact fun i j h ↦ P.radical_support v i j (not_lt.mpr h.le))

theorem nilInclusion_lie (x : P.N.parabolic) (v : P.N.radical.V) :
    ⁅x,P.nilInclusion v⁆ = P.nilInclusion (P.N.radical.action x v) :=
  Subtype.ext (P.N.radical_action x v).symm

theorem nilInclusion_range (y : P.N.parabolic) :
    P.N.projection y = 0 ↔ y ∈ P.nilInclusion.range := by
  rw [relative_kernel_iff]
  exact ⟨fun ⟨v,h⟩ ↦ ⟨v,Subtype.ext h⟩,fun ⟨v,h⟩ ↦ ⟨v,congrArg Subtype.val h⟩⟩

theorem positive_root (a : P.roots) :
    ⁅P.into P.grading,P.nilInclusion (P.rootsEquiv.symm (Pi.single a 1))⁆ =
    -P.rootGrade a • P.nilInclusion (P.rootsEquiv.symm (Pi.single a 1)) := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie ⁅P.grading.val,P.N.radicalEmbedding _⁆ =
    G.coords.lie (-P.rootGrade a • P.N.radicalEmbedding _)
  rw [G.coords.lie.map_lie,map_smul,P.grading_eq,P.rootsEquiv_symm,
    Langlands.RealCoveringGroups.matrixDiagonal_lie_single,rootGrade,neg_sub]

variable (X : Representations.{0} P.N.parabolicPair)

def nilSpan : Submodule ℂ X.V :=
  ⨆ v : P.N.radical.V, (X.action (P.nilInclusion v)).range

theorem nil_mem (v : P.N.radical.V) (w : X.V) :
    X.action (P.nilInclusion v) w ∈ P.nilSpan X :=
  Submodule.mem_iSup_of_mem v ⟨w,rfl⟩

def radicalPart : X.StableSubmodule :=
  (show ConnectedPair P.N.parabolicPair from P.realized.connected).stable X (P.nilSpan X) (by
    intro x
    change P.nilSpan X ≤ (P.nilSpan X).comap (X.action x)
    refine iSup_le fun v ↦ ?_
    rintro _ ⟨w,rfl⟩
    have he := DFunLike.congr_fun (X.action.map_lie x (P.nilInclusion v)) w
    rw [P.nilInclusion_lie,LieRing.of_associative_ring_bracket] at he
    change _ = X.action x (X.action _ w) - X.action _ (X.action x w) at he
    rw [Submodule.mem_comap,← sub_add_cancel (X.action x _) (X.action (P.nilInclusion v) (X.action x w)),← he]
    exact Submodule.add_mem _ (P.nil_mem X _ _) (P.nil_mem X _ _))

private theorem minimum_weight [FiniteDimensional ℂ X.V] [Nontrivial X.V]
    (H : P.N.parabolic) :
    ∃ φ : Module.Dual ℂ X.V, φ ≠ 0 ∧ ∀ (E : P.N.parabolic) (c : ℂ), 0 < c.re →
      ⁅H,E⁆ = c • E → φ.comp (X.action E) = 0 := by
  let D : Module.End ℂ (Module.Dual ℂ X.V) := (X.action H).dualMap
  let s := D.finite_spectrum.toFinset
  have mem (c) : c ∈ s ↔ D.HasEigenvalue c := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum,Set.Finite.mem_toFinset]
  obtain ⟨b,hb⟩ := Module.End.exists_eigenvalue D
  obtain ⟨μ,hμ,hmin⟩ := Finset.exists_min_image s Complex.re ⟨b,(mem b).mpr hb⟩
  obtain ⟨φ,hφ⟩ := ((mem μ).mp hμ).exists_hasEigenvector
  refine ⟨φ,hφ.2,fun E c hc he ↦ ?_⟩
  by_contra hn
  have h : D.HasEigenvector (μ - c) (φ.comp (X.action E)) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
    ext w
    have hv := DFunLike.congr_fun (X.action.map_lie H E) w
    rw [he,map_smul,LieRing.of_associative_ring_bracket] at hv
    change c • X.action E w = X.action H (X.action E w) - X.action E (X.action H w) at hv
    have hm := DFunLike.congr_fun hφ.apply_eq_smul (X.action E w)
    change φ (X.action H (X.action E w)) = μ * φ (X.action E w) at hm
    change φ (X.action E (X.action H w)) = (μ - c) * φ (X.action E w)
    have hd : X.action E (X.action H w) = X.action H (X.action E w) - c • X.action E w := by
      rw [hv]; abel
    rw [hd,map_sub,hm,map_smul,smul_eq_mul,sub_mul]
  have hle := hmin (μ - c) ((mem _).mpr (Module.End.hasEigenvalue_of_hasEigenvector h))
  rw [Complex.sub_re] at hle
  linarith

theorem nilSpan_ne_top [FiniteDimensional ℂ X.V] [Nontrivial X.V] : P.nilSpan X ≠ ⊤ := by
  obtain ⟨φ,hφ,h⟩ := P.minimum_weight X (P.into P.grading)
  have he : P.nilSpan X ≤ φ.ker := by
    apply iSup_le
    intro v
    rintro _ ⟨w,rfl⟩
    let L := φ.comp ((X.action.toLinearMap.comp P.nilInclusion).flip w)
    have hL : L = 0 := by
      refine ((Pi.basisFun ℂ P.roots).map P.rootsEquiv.symm).ext fun i ↦ ?_
      rw [Module.Basis.map_apply,Pi.basisFun_apply]
      exact DFunLike.congr_fun (h _ _ (by rw [Complex.neg_re]; exact neg_pos.mpr (P.rootGrade_neg i))
        (P.positive_root i)) w
    exact DFunLike.congr_fun hL v
  exact fun htop ↦ hφ (LinearMap.ker_eq_top.mp (top_unique (htop ▸ he)))

end Upq.Aq.Parabolic
end
