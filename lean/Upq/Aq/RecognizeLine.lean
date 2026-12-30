import Upq.Aq.IntegralTangent
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import Upq.Aq.WeaklyFair
import Upq.Aq.Descend

/-! # Weights of an arbitrary one-dimensional Levi module -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open CategoryTheory
namespace Parabolic
local notation "𝓘" => Fin (p+q)
variable (P : Parabolic G J) {Z : Representations.{0} P.pair}

section
theorem diagonal_action (h : Module.finrank ℂ Z.V = 1) (i : 𝓘) :
    ∃ m : ℤ, ∀ v, Z.action (P.diagonal i) v = (m : ℂ) • v := by
  let := FiniteDimensional.of_finrank_eq_succ h
  let b := Module.finBasisOfFinrankEq ℂ Z.V h
  let := Z.coaction
  let u := coefficientMatrix (C := P.B) b default default
  have hu : IsUnit u := by
    simpa only [Matrix.det_unique] using isUnit_det_coefficientMatrix (C := P.B) b
  have hc : Coalgebra.counit (R := ℂ) u = 1 := by
    unfold u
    rw [counit_coefficientMatrix,if_pos rfl]
  obtain ⟨D,he,hi⟩ := P.integral_tangent i
  obtain ⟨m,hm⟩ := hi u hu hc
  have hl : Z.action (P.diagonal i) = (m : ℂ) • LinearMap.id := by
    apply b.ext
    intro a
    rw [Subsingleton.elim a default,← he,Z.differential,coactComponent,LinearMap.comp_apply,
      coact_basis_eq_sum_coefficientMatrix,Fintype.sum_unique,LinearMap.tensorComponent_tmul,hm]
    rfl
  exact ⟨m,fun v ↦ LinearMap.congr_fun hl v⟩

variable {i j : Fin (p+q)}

theorem lie_unit (h : P.layout.block i = P.layout.block j) (hne : i ≠ j) :
    ⁅P.diagonal i,P.unitAt h⁆ = P.unitAt h := by
  apply Subtype.ext
  simpa only [if_pos rfl,if_neg hne,sub_zero] using! G.coords.generator_bracket i i i j

theorem lie_opposite (h : P.layout.block i = P.layout.block j) :
    ⁅P.unitAt h,P.unitAt h.symm⁆ = P.diagonal i - P.diagonal j := by
  apply Subtype.ext
  simpa only [if_pos rfl] using! G.coords.generator_bracket i j j i

/-! ## The differential is a sum of integral multiples of the block traces -/

theorem off_diagonal (hz : Module.finrank ℂ Z.V = 1)
    (h : P.layout.block i = P.layout.block j) (hne : i ≠ j) :
    Z.action (P.unitAt h) = 0 := by
  obtain ⟨m,hm⟩ := P.diagonal_action hz i
  have he := congrArg Z.action (P.lie_unit h hne)
  rw [Z.action.map_lie,LieRing.of_associative_ring_bracket] at he
  apply LinearMap.ext
  intro v
  nth_rw 1 [← he]
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,hm,hm,map_smul,sub_self]
  rfl

theorem action_const (hz : Module.finrank ℂ Z.V = 1)
    (h : P.layout.block i = P.layout.block j) :
    Z.action (P.diagonal i) = Z.action (P.diagonal j) := by
  by_cases hij : i = j
  · rw [hij]
  have he := congrArg Z.action (P.lie_opposite h)
  rw [Z.action.map_lie,P.off_diagonal hz h hij,zero_lie,map_sub] at he
  exact sub_eq_zero.mp he.symm

theorem block_weights (hz : Module.finrank ℂ Z.V = 1) :
    ∃ w : Fin J.length → ℤ, ∀ (i : 𝓘) (v : Z.V),
      Z.action (P.diagonal i) v = (w (P.layout.block i) : ℂ) • v := by
  choose f hf using P.layout.block_surjective
  choose w hw using fun k ↦ P.diagonal_action hz (f k)
  refine ⟨w,fun i v ↦ ?_⟩
  rw [P.action_const hz (hf (P.layout.block i)).symm,hw]

def matrixUnit (i j : 𝓘) : P.levi :=
  if h : P.layout.block i = P.layout.block j then P.unitAt h else 0

theorem as_sum (x : P.levi) : x =
    ∑ i, ∑ j, G.coords.lie x.val i j • P.matrixUnit i j := by
  apply Subtype.ext
  change x.val = P.levi.incl _
  simp only [map_sum,map_smul]
  refine (G.coords.generator_expansion x.val).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [matrixUnit]
  split
  · rfl
  next hn => rw [(P.levi_entries _).mp x.property _ _ hn,zero_smul,zero_smul]

theorem integral_traces (hz : Module.finrank ℂ Z.V = 1) :
    ∃ w : Fin J.length → ℤ, ∀ (x : P.levi) (v : Z.V),
      Z.action x v =
        (∑ i, (w (P.layout.block i) : ℂ) * G.coords.lie x.val i i) • v := by
  obtain ⟨w,hw⟩ := P.block_weights hz
  refine ⟨w,fun x v ↦ ?_⟩
  nth_rw 1 [P.as_sum x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have he : P.matrixUnit i i = P.diagonal i := by rw [matrixUnit,dif_pos rfl]; rfl
    rw [he,hw,smul_smul,mul_comm]
  · intro j _ hj
    rw [matrixUnit]
    split
    · rw [P.off_diagonal hz _ (Ne.symm hj),LinearMap.zero_apply,smul_zero]
    rw [map_zero,LinearMap.zero_apply,smul_zero]
  simp
end

/-! ## The differential determines the rational character by connectedness -/

theorem character_of_traces (hz : Module.finrank ℂ Z.V = 1)
    (h : ∀ (x : P.levi) (v : Z.V),
      Z.action x v = P.layout.traces (G.coords.lie x.val) • v) :
    P.character Z := by
  let := FiniteDimensional.of_finrank_eq_succ hz
  let := RowProjection.finite P
  let := Z.coaction
  let := P.realized.line.coaction
  let e : Z.V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq Z.V ℂ (hz.trans (Module.finrank_self ℂ).symm)
  let f : Z.V →ₗ[ℂ] P.realized.line.V := e.toLinearMap
  have hi : (f.rTensor P.B).comp Z.coaction.coact = P.realized.line.coaction.coact.comp f := by
    apply colinear_of_lieIntertwining_of_connected P.leviPresentation.separates P.realized.connected
    intro D v
    have hl : f (Z.action (P.pair.inclusion D) v) =
        P.realized.line.action (P.realized.levi.inclusion D) (f v) := by
      rw [h,map_smul,P.tangent_inclusion]
      exact (P.realized.line_action _ _).symm
    rw [Z.differential,P.realized.line.differential] at hl
    exact hl
  refine ⟨hz,h,?_⟩
  intro k v
  apply (show Function.Injective f from e.injective)
  rw [← atPoint_natural k f hi,map_smul]
  exact P.realized.line_point _ _

end Parabolic
end Upq.Aq

end
