import Upq.Aq.Relabel
import Upq.Units
import Upq.Aq.DeterminantLine
import Upq.Aq.BlockRepresentation
import Upq.Aq.InflateTwist
import Upq.Aq.InducingLine
import Upq.Aq.Section
import ClassicalFPP.SectionFourRestrictedPairCharacter

/-! # Common translation of the inducing line -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q} {H : UnitaryPair m n}

namespace Layout
variable (d : Layout J p q) (k : ℤ)

def shifted : Layout (shift k J) p q :=
  d.relabel (shiftIndex J k) (by intro i; rw [shift_col]; rfl) (by intro i; rw [shift_col]; rfl)

theorem shifted_block (i) : (d.shifted k).block i = shiftIndex J k (d.block i) :=
  d.relabel_block _ _ _ i

theorem shifted_traces (x : UnitaryMatrixLie p q) :
    (d.shifted k).traces x = d.traces x + (k:ℂ) * x.trace := by
  simp only [traces,shifted_block,shift_exp,Int.cast_add,add_mul,Finset.sum_add_distrib,
    Matrix.trace,Finset.mul_sum,Matrix.diag_apply]

theorem total_det {x : UnitaryMatrixLie p q} (hx : d.supported Eq x) :
    x.det = ∏ i : Fin J.length, (d.cut i x).det := by
  have ht : x.BlockTriangular d.block := fun i j h ↦ hx i j h.ne'
  refine ht.det.trans (Finset.prod_subset (Finset.subset_univ _) ?_)
  intro i _ hi
  have : IsEmpty (d.fiber i) :=
    ⟨fun u ↦ hi (Finset.mem_image.mpr ⟨u.val,Finset.mem_univ _,u.property⟩)⟩
  exact Matrix.det_isEmpty

theorem same_cut (x : UnitaryMatrixLie p q) (i : Fin J.length) :
    ((d.shifted k).cut (shiftIndex J k i) x).det = (d.cut i x).det := by
  let e : (d.shifted k).fiber (shiftIndex J k i) ≃ d.fiber i :=
    Equiv.subtypeEquivRight (fun j ↦ by rw [d.shifted_block,Equiv.apply_eq_iff_eq])
  exact Matrix.det_submatrix_equiv_self e (d.cut i x)

theorem shifted_det {x : UnitaryMatrixLie p q} (hx : d.supported Eq x) (hn : x.det ≠ 0) :
    (d.shifted k).determinants x = d.determinants x * x.det ^ k := by
  change (∏ i, ((d.shifted k).cut i x).det ^ exponent (shift k J) i) =
    (∏ i, (d.cut i x).det ^ exponent J i) * x.det ^ k
  rw [← (shiftIndex J k).prod_comp,d.total_det hx,← Finset.prod_zpow,← Finset.prod_mul_distrib]
  rw [d.total_det hx,Finset.prod_ne_zero_iff] at hn
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [shift_exp,d.same_cut,zpow_add₀ (hn i hi)]

end Layout

def Parabolic.shifted (P : Parabolic G J) (k : ℤ) : Parabolic G (shift k J) :=
  P.relabel (P.layout.shifted k) fun i ↦ by rw [P.layout.shifted_block]; rfl

/-! ## Restriction of the determinant of the defining representation -/

namespace DetPower
variable (P : Parabolic G J) (k : ℤ)
attribute [local instance] AlgHom.convGroup

abbrev onK := P.N.stage.ambientCharacter (ambient G k)

abbrev onPar := P.N.stage.parabolicCharacter (ambient G k)

def onLev : PairCharacter P.pair :=
  restrictPairCharacterLie (onK P k) P.levi.incl ⟨P.levi_inclusion,P.levi_adjoint⟩

theorem levi_diff (x : P.levi) :
    (onLev P k).differential x = (k:ℂ) * (G.coords.lie x.val).trace :=
  ambient_diff G k x.val

theorem proj_diff (x : P.N.parabolic) :
    (onPar P k).differential x = (onLev P k).differential (P.N.projection x) := by
  change (ambient G k).differential x.val = _
  rw [ambient_diff,levi_diff]
  simp only [Matrix.trace,Matrix.diag_apply,P.projection_entries,if_true]

theorem shifted_line {Z : Representations.{0} P.pair} (hz : P.character Z) :
    (P.shifted k).character (pairCharacterTwist (onLev P k) Z) := by
  refine ⟨hz.1,?_,?_⟩
  · intro (x : P.levi) (v : Z.V)
    refine (pairCharacterTwist_action (onLev P k) Z x v).trans ?_
    change _ = (P.layout.shifted k).traces (G.coords.lie x.val) • v
    rw [Layout.shifted_traces,hz.2.1,levi_diff,add_smul]
  intro a (v : Z.V)
  let b : P.B →ₐ[ℂ] ℂ := a
  let x := P.realized.matrix (toConv b)
  have hn : x.det ≠ 0 := by
    apply right_ne_zero_of_mul_eq_one (a := (P.realized.matrix (toConv b)⁻¹).det)
    rw [← Matrix.det_mul]
    exact (congrArg Matrix.det (P.realized.matrix_inv_mul (toConv b))).trans Matrix.det_one
  have he : b ((onLev P k).value : P.B) = x.det ^ k :=
    ambient_value G k (b.comp P.N.compact.coordinate.toAlgHom)
  refine (pairCharacterTwist_atPoint (onLev P k) Z b v).trans ?_
  change _ = (P.layout.shifted k).determinants x • v
  rw [Layout.shifted_det _ _ (P.realized.matrix_diag (toConv b)) hn,he,mul_comm,mul_smul]
  exact congrArg (fun w : Z.V ↦ x.det ^ k • w) (hz.2.2 b v)

def derived_twist (Z : Representations.{0} P.pair) (j : ℕ) :
    pairCharacterTwist (ambient G k) ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) ≅
      ((P.shifted k).N.rightInductionFunctor G.algebraic.preservesBracket j).obj (pairCharacterTwist (onLev P k) Z) :=
  P.induction_twist (ambient G k) (onK P k) (onPar P k) (onLev P k)
    ⟨rfl,fun _ ↦ rfl⟩ ⟨rfl,fun _ ↦ rfl⟩
    ⟨rfl,fun x ↦ (proj_diff P k x).symm⟩ Z j

end DetPower

theorem Induces.shift_by {X : Representations.{0} G.pair} (h : Induces G J X) (k : ℤ) :
    Induces G (shift k J) (pairCharacterTwist (DetPower.ambient G k) X) := by
  obtain ⟨P,Z,hz,⟨e⟩⟩ := h
  exact ⟨P.shifted k,_,DetPower.shifted_line P k hz,
    ⟨(characterTwistFunctor (DetPower.ambient G k)).mapIso e ≪≫
      DetPower.derived_twist P k Z P.N.degree⟩⟩

/-! ## Reversal of a common integral shift -/

/-- Matrix units under tensoring by the determinant of the whole group. -/
structure Twist (G : UnitaryPair p q) (X Y : Representations.{0} G.pair) (k : ℤ) where
  e : Y.V ≃ₗ[ℂ] X.V
  units : ∀ i j v, e (G.units Y i j v) =
    G.units X i j (e v) + (if i = j then (k:ℂ) else 0) • e v

namespace DetPower
variable (G) (X : Representations.{0} G.pair) (k : ℤ)

def twist : Twist G X (pairCharacterTwist (ambient G k) X) k where
  e := LinearEquiv.refl ℂ X.V
  units := by
    intro i j (v : X.V)
    refine (pairCharacterTwist_action (ambient G k) X (G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)) v).trans ?_
    refine congrArg (fun t : ℂ ↦ G.units X i j v + t • v) ?_
    rw [ambient_diff,G.coords.lie_generatorUnit]
    split
    · subst j
      rw [Matrix.trace_single_eq_same,mul_one]
    · rename_i h
      rw [Matrix.trace_single_eq_of_ne _ _ _ (finSumFinEquiv.injective.ne h),mul_zero]

def cancel :
    pairCharacterTwist (ambient G (-k)) (pairCharacterTwist (ambient G k) X) ≅ X := by
  refine Representations.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    (pairCharacterTwist_cancel_intertwines (ambient G k) (ambient G (-k)) ?_ ?_ X).1
  · apply G.algebraic.separates
    intro b
    have hn := (((ambient G k).value.isGroupLikeElem_val.isUnit).map b).ne_zero
    rw [map_mul,map_one,ambient_value,ambient_value,zpow_neg,mul_inv_cancel₀]
    exact (ambient_value G k b) ▸ hn
  · intro x
    rw [ambient_diff,ambient_diff,Int.cast_neg,neg_mul,add_neg_cancel]

theorem shift_cancel (k : ℤ) (J : Columns) : shift (-k) (shift k J) = J := by
  induction J with
  | nil => rfl
  | cons c J ih =>
    change (c.shift k).shift (-k) :: shift (-k) (shift k J) = _
    rw [ih]
    simp [Column.shift]

end DetPower

theorem det_twist (G : UnitaryPair p q) (X : Representations.{0} G.pair) (k : ℤ) :
    ∃ Y, Nonempty (Twist G X Y k) ∧ ∀ {I}, Signature I p q →
      (Induces G I X ↔ Induces G (shift k I) Y) := by
  refine ⟨_,⟨DetPower.twist G X k⟩,fun {I} _ ↦ ⟨fun h ↦ h.shift_by k,fun h ↦ ?_⟩⟩
  have hh := h.shift_by (-k)
  rw [DetPower.shift_cancel] at hh
  exact hh.transport (DetPower.cancel G X k).symm

end Upq.Aq

end
