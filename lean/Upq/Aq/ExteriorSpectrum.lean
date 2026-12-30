import ClassicalFPP.ExteriorGradingSpectrum
import AlgebraicFPP.GradeBoundTensor
import Upq.Aq.CompactTangent

/-! # Bounds on the weights of a nonzero tensor map -/

noncomputable section
section
open ClassicalFPP ClassicalFPP.LieCochain Module
open scoped Classical TensorProduct
namespace Upq.Aq
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  {A : Module.End ℂ V} {B : Module.End ℂ W} {C : Module.End ℂ U} {b c : ℝ}

namespace ExteriorWeight

theorem linear_zero (h : GradeBound A b) (f : V →ₗ[ℂ] W)
    (hf : ∀ (z : ℂ) v, A v = z • v → z.re ≤ b → f v = 0) : f = 0 :=
  LinearMap.ext fun v ↦ h (LinearMap.ker f) (fun z hz w hw ↦ hf z w hw hz) v

theorem tensor (h : GradeBound A b) (k : GradeBound B c) (f : (V ⊗[ℂ] W) →ₗ[ℂ] U)
    (hn : f ≠ 0) (hm : ∀ v w, C (f (v ⊗ₜ[ℂ] w)) = f (A v ⊗ₜ[ℂ] w) + f (v ⊗ₜ[ℂ] B w))
    (a : ℝ) (ha : ∀ (z : ℂ) u, C u = z • u → u ≠ 0 → a ≤ z.re) : a ≤ b+c := by
  have hT := h.tensor k (A.rTensor W + B.lTensor V) (fun v w ↦ by simp)
  have he : f.comp (A.rTensor W + B.lTensor V) = C.comp f := by
    apply TensorProduct.ext'
    intro x y
    simp [hm]
  by_contra! hlt
  apply hn
  apply linear_zero hT
  intro z v hv hz
  by_contra hf
  have hv' : C (f v) = z • f v := (LinearMap.congr_fun he.symm v).trans
    ((congrArg f hv).trans (map_smul f z v))
  exact hlt.not_ge ((ha _ _ hv' hf).trans hz)

section
/-! ## Exterior weights of a quotient of a space with an eigenbasis -/

variable {ι : Type} [Fintype ι] (e : Basis ι ℂ V) (L : V →ₗ[ℂ] W)
  (d : ι → ℂ) (hd : ∀ i, B (L (e i)) = d i • L (e i))

omit [Fintype ι] in
include hd in
theorem exterior_intertwining (n : ℕ) :
    ∃ D : Module.End ℂ V, (∀ i, D (e i) = d i • e i) ∧
      ∀ v, exteriorPower.map n L (exteriorAction D n v) =
        exteriorAction B n (exteriorPower.map n L v) := by
  let D := e.constr ℂ (fun i ↦ d i • e i)
  have he (i) : D (e i) = d i • e i := e.constr_basis ℂ _ _
  have h : L.comp D = B.comp L := by
    apply e.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he, map_smul, hd]
  exact ⟨D,he,exteriorAction_natural L D B (LinearMap.congr_fun h) n⟩

open Finset

include hd in
theorem exterior (hL : Function.Surjective L) (n : ℕ) :
    GradeBound (exteriorAction B n) (∑ i, max 0 (d i).re) := by
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨D,he,hD⟩ := exterior_intertwining e L d hd n
  intro S hS v
  obtain ⟨u,rfl⟩ := exteriorPower.map_surjective (n := n) hL v
  suffices h : ⊤ ≤ S.comap (exteriorPower.map n L) from h (Submodule.mem_top)
  rw [← (e.exteriorPower n).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  refine hS (∑ i ∈ s.val, d i) ?_ (exteriorPower.map n L (e.exteriorPower n s)) ?_
  · rw [Complex.re_sum]
    exact (sum_le_sum (fun i _ ↦ le_max_right 0 (d i).re)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ le_max_left _ _))
  · rw [← hD,exteriorAction_eigenbasis D e d he,map_smul]
end

end ExteriorWeight

end Upq.Aq
end

section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

/-! ## Matrix units and the diagonal in the compact Lie algebra -/

local notation "𝓘" => Fin (p+q)
attribute [local instance] AlgHom.convGroup
namespace Rows
variable (G : UnitaryPair p q)

local notation "𝔨" => compactLie G
local notation "𝓜" => UnitaryMatrixLie p q

abbrev cut : 𝓜 →ₗ[ℂ] (𝓜) :=
  Layout.blockPart (p := p) (q := q) fun i ↦ decide (i.val < p)

theorem cut_apply (X : 𝓜) (i j) :
    cut (p := p) (q := q) X i j = if i.val < p ↔ j.val < p then X i j else 0 := by
  simp only [cut,Layout.blockPart,LinearMap.coe_mk,AddHom.coe_mk,equalWeightBlockPart,
    Matrix.of_apply,decide_eq_decide]

def project : 𝓜 →ₗ[ℂ] (𝔨) :=
  (G.coords.lie.symm.toLinearMap.comp cut).codRestrict (𝔨).toSubmodule fun X ↦ by
    apply (compact_iff G _).mpr
    change splits (p := p) (q := q) (G.coords.lie (G.coords.lie.symm (cut X)))
    rw [G.coords.lie.apply_symm_apply]
    intro i j h
    rw [cut_apply,if_neg h]

theorem project_matrix (X : 𝓜) :
    G.coords.lie (project G X).val = cut X := G.coords.lie.apply_symm_apply _

theorem project_section (x : 𝔨) : project G (G.coords.lie x.val) = x := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (project G _).val = G.coords.lie x.val
  rw [project_matrix]
  ext i j
  rw [cut_apply]
  split
  · rfl
  exact ((compact_iff G x.val).mp x.property i j ‹_›).symm

theorem project_onto : Function.Surjective (project G) :=
  fun x ↦ ⟨_,project_section G x⟩

abbrev unit (i j : 𝓘) : 𝔨 := project G (Matrix.single i j 1)

theorem unit_matrix (i j k l : 𝓘) :
    G.coords.lie (unit G i j).val k l =
      if k.val < p ↔ l.val < p then if i = k ∧ j = l then 1 else 0 else 0 := by
  rw [unit,project_matrix,cut_apply,Matrix.single_apply]

theorem unit_single (i j : 𝓘) :
    G.coords.lie (unit G i j).val = Matrix.single i j (if i.val < p ↔ j.val < p then 1 else 0) := by
  ext a b
  rw [unit_matrix,Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    simp
  simp only [if_neg h,ite_self]

theorem unit_weight (t : 𝓘 → ℂ) (i j : 𝓘) :
    ⁅diag G t,unit G i j⁆ = (t i - t j) • unit G i j := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie ⁅(diag G t).val,(unit G i j).val⁆ =
    G.coords.lie ((t i - t j) • (unit G i j).val)
  rw [G.coords.lie.map_lie,map_smul,diag_matrix,unit_single,
    Langlands.RealCoveringGroups.matrixDiagonal_lie_single]

end Rows

section
/-! ## The trace of the full nilradical bounds all compact exterior weights -/

open Rows
namespace Parabolic
variable (P : Parabolic G J)
open LieCochain
variable (z : ℕ → ℤ)


def weights (i : 𝓘) : ℂ := z (P.layout.block i).val

abbrev central := P.compactDiagonal (P.weights z)

abbrev centralLevi := P.inLevi (P.central z)
abbrev centralUpper := P.into (P.centralLevi z)

theorem central_matrix : G.coords.lie (P.centralUpper z).val = Matrix.diagonal (P.weights z) :=
  Rows.diag_matrix G _

def totalShift := P.N.determinant.differential (P.centralUpper z)

theorem totalShift_eq (hz : Antitone z) :
    (P.totalShift z).re =
      ∑ a : 𝓘 × 𝓘, max 0 (P.weights z a.1 - P.weights z a.2).re := by
  rw [totalShift,P.determinant,← P.layout.root_sum (fun i ↦ G.coords.lie (P.centralUpper z).val i i),
    P.central_matrix,Fintype.sum_prod_type,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
  split
  next h =>
    symm
    apply max_eq_right
    simp only [Complex.sub_re,weights,Complex.intCast_re,sub_nonneg]
    exact_mod_cast hz (show (P.layout.block i).val ≤ (P.layout.block j).val from h.le)
  next h =>
    rw [Complex.zero_re]
    symm
    apply max_eq_left
    simp only [Complex.sub_re,weights,Complex.intCast_re,sub_nonpos]
    exact_mod_cast hz (show (P.layout.block j).val ≤ (P.layout.block i).val from le_of_not_gt h)

abbrev compactQuotient := P.compactLevi.toSubmodule.mkQ.comp (Rows.project G)

theorem compactQuotient_onto : Function.Surjective P.compactQuotient :=
  (Submodule.Quotient.mk_surjective _).comp (Rows.project_onto G)

theorem quotient_weight (a : 𝓘 × 𝓘) :
    quotientAdjointLieHom P.compactLevi (P.central z)
      (P.compactQuotient (Matrix.stdBasis ℂ (𝓘) (𝓘) a)) =
    (P.weights z a.1 - P.weights z a.2) • P.compactQuotient (Matrix.stdBasis ℂ (𝓘) (𝓘) a) := by
  obtain ⟨i,j⟩ := a
  rw [Matrix.stdBasis_eq_single]
  change P.compactLevi.toSubmodule.mkQ ⁅Rows.diag G (P.weights z),Rows.unit G i j⁆ =
    _ • P.compactLevi.toSubmodule.mkQ (Rows.unit G i j)
  rw [Rows.unit_weight,map_smul]

theorem exterior_bound (hz : Antitone z) (n : ℕ) :
    GradeBound (relativeExteriorAction P.compactLevi n (P.central z)) (P.totalShift z).re := by
  refine Eq.mpr (congrArg (GradeBound (relativeExteriorAction P.compactLevi n (P.central z)))
    (P.totalShift_eq z hz)) ?_
  exact ExteriorWeight.exterior (B := quotientAdjointLieHom P.compactLevi (P.central z))
    (Matrix.stdBasis ℂ (𝓘) (𝓘)) P.compactQuotient (fun a ↦ P.weights z a.1 - P.weights z a.2)
    (P.quotient_weight z) P.compactQuotient_onto n

end Parabolic
end

end Upq.Aq
end

end
