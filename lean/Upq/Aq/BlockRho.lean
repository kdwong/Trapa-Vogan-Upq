import AlgebraicFPP.RelativeNormalizedKernel
import Upq.Aq.RootCount

/-! # The determinant differential on the whole parabolic -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Parabolic
variable (P : Parabolic G J)


abbrev roots := {ij : Fin (p+q) × Fin (p+q) // P.layout.block ij.1 < P.layout.block ij.2}

theorem radical_support (v : P.N.radical.V) :
    P.layout.supported (· < ·) (G.coords.lie (P.N.radicalEmbedding v)) :=
  (P.radical_iff _).mp (LinearMap.mem_range_self _ v)

def rootsEquiv : P.N.radical.V ≃ₗ[ℂ] (P.roots → ℂ) :=
  (LinearEquiv.ofInjective _ P.N.radical_injective).trans
    (Central.coordinates G.coords.lie (fun i j ↦ P.layout.block i < P.layout.block j)
      _ P.radical_iff)

theorem rootsEquiv_symm (a : P.roots) :
    G.coords.lie (P.N.radicalEmbedding (P.rootsEquiv.symm (Pi.single a 1))) =
      Matrix.single a.val.1 a.val.2 1 := by
  let e := LinearEquiv.ofInjective P.N.radicalEmbedding P.N.radical_injective
  let c := Central.coordinates G.coords.lie (fun i j ↦ P.layout.block i < P.layout.block j)
    _ P.radical_iff
  change G.coords.lie (e (e.symm (c.symm (Pi.single a 1)))).val = _
  rw [e.apply_symm_apply]
  exact Central.coordinates_symm G.coords.lie
    (fun i j ↦ P.layout.block i < P.layout.block j) _ P.radical_iff a

theorem root_diagonal (x : P.N.parabolic) (a : P.roots) :
    (P.rootsEquiv.conj (P.N.radical.action x)) (Pi.single a 1) a =
      G.coords.lie x.val a.val.1 a.val.1 - G.coords.lie x.val a.val.2 a.val.2 := by
  rw [LinearEquiv.conj_apply_apply]
  change G.coords.lie (P.N.radicalEmbedding (P.N.radical.action x
    (P.rootsEquiv.symm (Pi.single a 1)))) a.val.1 a.val.2 = _
  rw [P.N.radical_action,G.coords.lie.map_lie,P.rootsEquiv_symm,
    LieRing.of_associative_ring_bracket,Matrix.sub_apply,Matrix.mul_single_apply_same,
    Matrix.single_mul_apply_same,mul_one,one_mul]

theorem determinant_sum (x : P.N.parabolic) :
    P.N.determinant.differential x =
      ∑ a : P.roots, (G.coords.lie x.val a.val.1 a.val.1 - G.coords.lie x.val a.val.2 a.val.2) := by
  rw [P.N.determinant_apply,← LinearMap.trace_conj' _ P.rootsEquiv,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ P.roots),LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace]
  exact Finset.sum_congr rfl fun a _ ↦ P.root_diagonal x a

end Parabolic

section
/-! ## The half-sum of the roots of the nilradical on a block -/

open Finset

def detWeight (J : Columns) (i : Fin J.length) : ℤ :=
  (rank (J.drop (i.val+1)) : ℤ) - rank (J.take i.val)

namespace Layout
open Rows

theorem block_count (d : Layout J p q) (k : Fin J.length) :
    (univ.filter (fun i ↦ d.block i = k)).card = J[k].size := by
  rw [← Nat.cast_id ((univ.filter _).card),← sum_boole,sum_rows,Column.size]
  simp only [Layout.block,first,second,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    sum_boole,Nat.cast_id,d.top_count,d.bot_count]

theorem block_sum (d : Layout J p q) (P : Fin J.length → Prop) [DecidablePred P] :
    (univ.filter (fun i ↦ P (d.block i))).card =
      ∑ j : Fin J.length, if P j then J[j].size else 0 := by
  simpa only [d.block_count] using fiber_card d.block P

theorem after (J : Columns) (i : Fin J.length) :
    (∑ j : Fin J.length, if i < j then J[j].size else 0) = rank (J.drop (i.val+1)) := by
  induction J with
  | nil => exact Fin.elim0 i
  | cons c J ih =>
    simp only [List.length_cons] at i ⊢
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false,if_false,zero_add,Fin.succ_pos,if_true]
      exact column_sum J Column.size
    | succ k =>
      rw [Fin.sum_univ_succ]
      simpa using ih k

theorem before (J : Columns) (i : Fin J.length) :
    (∑ j : Fin J.length, if j < i then J[j].size else 0) = rank (J.take i.val) := by
  induction J with
  | nil => exact Fin.elim0 i
  | cons c J ih =>
    simp only [List.length_cons] at i ⊢
    cases i using Fin.cases with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_succ]
      simp
      exact ih k

theorem later (d : Layout J p q) (i : Fin J.length) :
    (univ.filter (fun j ↦ i < d.block j)).card = rank (J.drop (i.val+1)) :=
  (d.block_sum (fun j ↦ i < j)).trans (after J i)

theorem earlier (d : Layout J p q) (i : Fin J.length) :
    (univ.filter (fun j ↦ d.block j < i)).card = rank (J.take i.val) :=
  (d.block_sum (fun j ↦ j < i)).trans (before J i)

theorem root_sum (d : Layout J p q) (x : Fin (p+q) → ℂ) :
    (∑ i, ∑ j, if d.block i < d.block j then x i - x j else 0) =
      ∑ i, (detWeight J (d.block i) : ℂ) * x i := by
  have he (i j) : (if d.block i < d.block j then x i - x j else 0) =
      (if d.block i < d.block j then x i else 0) -
      (if d.block i < d.block j then x j else 0) := by split <;> simp
  simp only [he,sum_sub_distrib]
  rw [sum_comm (f := fun i j ↦ if d.block i < d.block j then x j else 0),← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter,← sum_filter,sum_const,sum_const,d.later,d.earlier]
  simp only [detWeight,Int.cast_sub,Int.cast_natCast,sub_mul,nsmul_eq_mul]

end Layout

namespace Parabolic
variable (P : Parabolic G J)

theorem determinant (x : P.N.parabolic) :
    P.N.determinant.differential x =
      ∑ i, (detWeight J (P.layout.block i) : ℂ) * G.coords.lie x.val i i := by
  let F (a : Fin (p+q) × Fin (p+q)) := G.coords.lie x.val a.1 a.1 - G.coords.lie x.val a.2 a.2
  let S (a : Fin (p+q) × Fin (p+q)) := P.layout.block a.1 < P.layout.block a.2
  have h : (∑ a : P.roots, F a.val) = ∑ a, if S a then F a else 0 := by
    rw [← sum_filter]
    exact (sum_subtype (p := S) _ (fun a ↦ by simp) F).symm
  rw [P.determinant_sum]
  change (∑ a : P.roots, F a.val) = _
  rw [h,Fintype.sum_prod_type]
  exact P.layout.root_sum (fun i ↦ G.coords.lie x.val i i)

end Parabolic
end

end Upq.Aq

end
