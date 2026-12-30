import AlgebraicFPP.UnitaryGeneratorMatrix
import AlgebraicFPP.RelativeNormalizedAction
import ClassicalFPP.RationalCoinducedFiniteSupport
import Upq.Aq.BlockRho
import ClassicalFPP.SectionFourRelativeFullRho
import Upq.Aq.ExteriorProduct

/-! # The full Cartan shift and evaluation on rational coinduction -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Parabolic
variable (P : Parabolic G J)

section
variable {h : Type} [LieRing h] [LieAlgebra ℂ h]

theorem full_rho (i : h →ₗ⁅ℂ⁆ P.N.parabolic) (H : h) :
    relativeFullCartanRho P.N i H =
      (1/2:ℂ) * ∑ a, (detWeight J (P.layout.block a) : ℂ) * G.coords.lie (i H).val a a := by
  have he := LinearMap.congr_fun (relativeDeterminant_fullCartan P.N i) H
  change P.N.determinant.differential (i H) = (2:ℕ) • relativeFullCartanRho P.N i H at he
  rw [← P.determinant,he,two_smul]
  ring

theorem restored (i : Fin J.length) :
    2 * exponent J i + detWeight J i = J[i].center + 1 - rank J := by
  rw [restored_center,detWeight]
  omega

variable (Z : Representations.{0} P.pair)

abbrev ev : (P.N.normalizedCoinductionFunctor.obj Z).V →ₗ[ℂ] Z.V :=
  RationalCoinduction.inducingEvaluation P.N.parabolic
    (P.N.normalizedInflationFunctor.obj Z) P.N.ambient_bracket

/-- The two parts of the parabolic action at the unit, with the
determinant of the nilradical included exactly once. -/
theorem ev_action (x : P.N.parabolic) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    P.ev Z ((P.N.normalizedCoinductionFunctor.obj Z).action x.val v) =
      Z.action (P.N.projection x) (P.ev Z v) + P.N.determinant.differential x • P.ev Z v := by
  rw [P.N.determinant_apply,← P.N.normalized_action_trace]
  exact (RationalCoinduction.inducingEvaluation_intertwines P.N.parabolic
    (P.N.normalizedInflationFunctor.obj Z) P.N.ambient_bracket).1 x v
end

section
/-! ## Evaluation on individual roots of a parabolic -/

variable {i j : Fin (p+q)}

def root (h : P.layout.block i ≤ P.layout.block j) : P.N.parabolic :=
  ⟨G.coords.generatorUnit i j,by
    rw [P.parabolic_entries,G.coords.lie_generatorUnit]
    exact fun a b h' ↦ matrixSupportedLie_single
      (fun u v ↦ P.layout.block u ≤ P.layout.block v) (fun _ _ _ ↦ le_trans)
      i j h 1 a b (not_le.mpr h')⟩

def unitAt (h : P.layout.block i = P.layout.block j) : P.levi :=
  ⟨G.coords.generatorUnit i j,by
    rw [P.levi_entries,G.coords.lie_generatorUnit]
    exact matrixSupportedLie_single (fun u v ↦ P.layout.block u = P.layout.block v)
      (fun _ _ _ ↦ Eq.trans) i j h 1⟩

theorem matrix_unit (h : P.layout.block i = P.layout.block j) :
    G.coords.lie (P.unitAt h).val = Matrix.single i j 1 :=
  G.coords.lie_generatorUnit i j

theorem root_matrix (h : P.layout.block i ≤ P.layout.block j) :
    G.coords.lie (P.root h).val = Matrix.single i j 1 :=
  G.coords.lie_generatorUnit i j

theorem project_root (h : P.layout.block i ≤ P.layout.block j) :
    G.coords.lie (P.N.projection (P.root h)).val =
      if P.layout.block i = P.layout.block j then Matrix.single i j 1 else 0 := by
  ext a b
  rw [P.projection_entries,P.root_matrix]
  by_cases he : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := he
    split <;> rfl
  split_ifs <;> simp [he]

theorem project_zero (h : P.layout.block i < P.layout.block j) :
    P.N.projection (P.root h.le) = 0 := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (P.N.projection (P.root h.le)).val = G.coords.lie 0
  rw [P.project_root,if_neg h.ne,map_zero]

abbrev toDiagonal : P.levi →ₗ⁅ℂ⁆ P.layout.diag G :=
  LieSubalgebra.inclusion (fun x hx ↦ (P.levi_entries x).mp hx)

def weight (i : Fin (p+q)) : ℤ :=
  exponent J (P.layout.block i) + detWeight J (P.layout.block i)

private theorem weighted_single (a : Fin (p+q) → ℂ) :
    ∑ k, a k * Matrix.single i j (1:ℂ) k k = if i = j then a i else 0 := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases hij : i = j <;> simp [hij,eq_comm]
  intro k _ hk
  simp [Ne.symm hk]

theorem determinant_root (h : P.layout.block i ≤ P.layout.block j) :
    P.N.determinant.differential (P.root h) =
      if i = j then (detWeight J (P.layout.block i) : ℂ) else 0 := by
  rw [P.determinant,P.root_matrix,weighted_single]

theorem root_weight (h : P.layout.block i = P.layout.block j) :
    P.layout.traces (G.coords.lie (P.N.projection (P.root h.le)).val) +
      P.N.determinant.differential (P.root h.le) = if i = j then (P.weight i : ℂ) else 0 := by
  rw [P.project_root,if_pos h,P.determinant_root,Layout.traces,weighted_single]
  split <;> simp [weight]

theorem ev_zero (Z : Representations.{0} P.pair) (h : P.layout.block i < P.layout.block j)
    (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    P.ev Z ((P.N.normalizedCoinductionFunctor.obj Z).action (P.root h.le).val v) = 0 := by
  have hn : i ≠ j := fun e ↦ h.ne (congrArg P.layout.block e)
  rw [P.ev_action,P.project_zero h,P.determinant_root,if_neg hn,map_zero,
    LinearMap.zero_apply,zero_smul,add_zero]
end

end Parabolic

/-! ## The three blocks of the normalized inducing representation -/

namespace Relative
variable {p' q' : ℕ} {H : UnitaryPair p' q'} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {X : Representations.{0} G.pair} {P : Parabolic H (frame p q m n e hn ha)}
  {Z : Representations.{0} P.pair}


/-- A choice of the coordinates that occur in the definition of the exterior product. -/
structure ProductCoordinates (X : Representations.{0} G.pair) (Z : Representations.{0} P.pair) where
  f : X.V ≃ₗ[ℂ] Z.V
  s : Middle e hn ha P.layout
  action : ∀ x v, Z.action x (f v) =
    f (X.action (G.coords.lie.symm ((H.coords.lie (x : H.g)).submatrix s.idx s.idx)) v) +
    P.layout.traces (H.coords.lie (x : H.g)) • f v

theorem product_coordinates (h : Product e hn ha G H P X Z) :
    Nonempty (ProductCoordinates X Z) := by
  obtain ⟨s,f,hf,_⟩ := h
  exact ⟨f,s,hf⟩

namespace ProductCoordinates
variable (C : ProductCoordinates X Z)

def middleMap : P.levi →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  (C.s.matrixLie (H := H)).comp P.toDiagonal

theorem middle_block (i j : Fin (p+q)) :
    P.layout.block (C.s.idx i) = P.layout.block (C.s.idx j) :=
  (C.s.member i).trans (C.s.member j).symm

theorem middle_single (i j : Fin (p+q)) :
    C.middleMap (P.N.projection (P.root (C.middle_block i j).le)) = Matrix.single i j (1:ℂ) := by
  change (H.coords.lie (P.N.projection _).val).submatrix C.s.idx C.s.idx = _
  rw [P.project_root,if_pos (C.middle_block i j)]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.single_apply,C.s.idx.injective.eq_iff]

theorem middle_outer {i j : Fin (p'+q')} (hi : (P.layout.block i).val ≠ 1)
    (h : P.layout.block i = P.layout.block j) :
    C.middleMap (P.N.projection (P.root h.le)) = 0 := by
  change (H.coords.lie (P.N.projection _).val).submatrix C.s.idx C.s.idx = _
  rw [P.project_root,if_pos h]
  ext a b
  have ha : i ≠ C.s.idx a := fun e ↦ hi (e.symm ▸ C.s.member_val a)
  simp [ha]

def eval : (P.N.normalizedCoinductionFunctor.obj Z).V →ₗ[ℂ] X.V := C.f.symm.toLinearMap.comp (P.ev Z)

theorem eval_action (x : P.N.parabolic) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.eval ((P.N.normalizedCoinductionFunctor.obj Z).action x.val v) =
      X.action (G.coords.lie.symm ((H.coords.lie (P.N.projection x).val).submatrix
        C.s.idx C.s.idx)) (C.eval v) +
      (P.layout.traces (H.coords.lie (P.N.projection x).val) + P.N.determinant.differential x) •
        C.eval v := by
  have he (v : (P.N.normalizedCoinductionFunctor.obj Z).V) : C.f (C.eval v) = P.ev Z v := C.f.apply_symm_apply _
  apply C.f.injective
  rw [he,P.ev_action,map_add,map_smul,add_smul,← add_assoc,← C.action _ (C.eval v),he]

theorem middle_weight (i : Fin (p+q)) :
    exponent (frame p q m n e hn ha) (P.layout.block (C.s.idx i)) = 0 ∧
    detWeight (frame p q m n e hn ha) (P.layout.block (C.s.idx i)) = 0 := by
  have hi : P.layout.block (C.s.idx i) =
      (⟨1,by simp [frame]⟩ : Fin (frame p q m n e hn ha).length) := C.s.member i
  rw [hi]
  simp [exponent,detWeight,frame,Column.size]

theorem first_weight (a : Fin (p'+q')) (h : (P.layout.block a).val = 0) :
    exponent (frame p q m n e hn ha) (P.layout.block a) = e ∧
    detWeight (frame p q m n e hn ha) (P.layout.block a) = (p:ℤ)+q+m+n := by
  have hi : P.layout.block a = (⟨0,by simp [frame]⟩ : Fin (frame p q m n e hn ha).length) :=
    Fin.ext h
  rw [hi]
  simp [exponent,detWeight,frame,Column.size]
  omega

theorem last_weight (a : Fin (p'+q')) (h : (P.layout.block a).val = 2) :
    exponent (frame p q m n e hn ha) (P.layout.block a) = -e ∧
    detWeight (frame p q m n e hn ha) (P.layout.block a) = -((p:ℤ)+q+m+n) := by
  have hi : P.layout.block a = (⟨2,by simp [frame]⟩ : Fin (frame p q m n e hn ha).length) :=
    Fin.ext h
  rw [hi]
  simp [exponent,detWeight,frame,Column.size]
  omega

theorem eval_middle (i j : Fin (p+q)) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.eval ((P.N.normalizedCoinductionFunctor.obj Z).action
      (H.coords.generatorUnit (C.s.idx i) (C.s.idx j)) v) =
    X.action (G.coords.generatorUnit i j) (C.eval v) := by
  change C.eval ((P.N.normalizedCoinductionFunctor.obj Z).action (P.root (C.middle_block i j).le).val v) = _
  rw [C.eval_action,P.root_weight (C.middle_block i j),Parabolic.weight,
    (C.middle_weight i).1,(C.middle_weight i).2,add_zero,Int.cast_zero,ite_self,zero_smul,add_zero]
  exact congrArg (fun a ↦ X.action (G.coords.lie.symm a) (C.eval v)) (C.middle_single i j)

theorem eval_outer_unit {a b : Fin (p'+q')} (ha' : (P.layout.block a).val ≠ 1)
    (h : P.layout.block a = P.layout.block b) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.eval ((P.N.normalizedCoinductionFunctor.obj Z).action (P.root h.le).val v) =
      (if a = b then (P.weight a : ℂ) else 0) • C.eval v := by
  rw [C.eval_action,P.root_weight h]
  change X.action (G.coords.lie.symm (C.middleMap _)) (C.eval v) + _ = _
  rw [C.middle_outer ha' h,map_zero,map_zero,LinearMap.zero_apply,zero_add]

theorem eval_outer (a : Fin (p'+q')) (ha' : (P.layout.block a).val ≠ 1)
    (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.eval ((P.N.normalizedCoinductionFunctor.obj Z).action (H.coords.generatorUnit a a) v) =
      (((exponent (frame p q m n e hn ha) (P.layout.block a) : ℂ)) +
        (detWeight (frame p q m n e hn ha) (P.layout.block a) : ℂ)) • C.eval v := by
  have h := C.eval_outer_unit ha' (b := a) rfl v
  rw [if_pos rfl,Parabolic.weight,Int.cast_add] at h
  exact h

theorem eval_zero {a b : Fin (p'+q')} (h : P.layout.block a < P.layout.block b)
    (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.eval ((P.N.normalizedCoinductionFunctor.obj Z).action (H.coords.generatorUnit a b) v) = 0 := by
  change C.f.symm (P.ev Z ((P.N.normalizedCoinductionFunctor.obj Z).action (P.root h.le).val v)) = 0
  rw [P.ev_zero Z h,map_zero]

end ProductCoordinates
end Relative

end Upq.Aq

end
