import Upq.Aq.CompactDeterminant
import Upq.Aq.Minimum
import AlgebraicFPP.HighestGradeExterior
import AlgebraicFPP.HighestGradeLine
import Upq.Aq.CoinducedAction
import Upq.Aq.Section

/-! # The maximum exterior grade -/

noncomputable section
section
open ClassicalFPP ClassicalFPP.LieCochain Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Relative.Wedge
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m j : ℕ}

def positives (p m : ℕ) : Finset (Root p m) := univ.map Function.Embedding.inl

theorem card_positives (p m : ℕ) : (positives p m).card = middle p m := by
  rw [positives,card_map,card_univ,count]

theorem positive_iff (a : Root p m) : a ∈ positives p m ↔ 0 < signed a := by
  cases a with
  | inl a => simp [positives,signed,grade_pos]
  | inr a =>
    have h := grade_pos a
    simp [positives,signed,not_lt.mpr h.le]

theorem signed_ne (a : Root p m) : signed a ≠ 0 := by
  cases a with
  | inl a => exact (grade_pos a).ne'
  | inr a => exact neg_ne_zero.mpr (grade_pos a).ne'

def weight (s : Finset (Root p m)) : ℂ := ∑ a ∈ s, (signed a : ℂ)

theorem weight_positive (p m : ℕ) :
    weight (positives p m) = 2 * m * ((p:ℂ) + m) := by
  rw [weight,positives,sum_map,← χ_D,← trace,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Pos p m)),
    LinearMap.toMatrix_eq_toMatrix',plus,LinearMap.toMatrix'_toLin',diagonal,
    Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.diagonal_apply_eq]
  rfl

theorem threshold (p q m : ℕ) : weight (positives p m) = floorWeight p q m (-(q:ℤ)) := by
  simp [weight_positive,floorWeight,neg_add_cancel_comm]

section
/-! ## The unique line of maximal weight -/

abbrev base (p m : ℕ) := Pi.basisFun ℂ (Root p m)

theorem base_weight (a : Root p m) : action (D p m) (base p m a) =
    (signed a : ℂ) • base p m a := by
  rw [action_diagonal]
  ext b
  simp [Matrix.diagonal_toLin',base,Pi.basisFun_apply,Pi.single_apply]
  split <;> simp_all

abbrev topWedge (p m j : ℕ) [LinearOrder (Root p m)] :=
  HighestGrade.wedge (base p m) (positives p m) j

theorem highest (p q m j : ℕ) [LinearOrder (Root p m)] :
    HighestGrade (exteriorAction (action (D p m)) j) (floorWeight p q m (-(q:ℤ)))
      (topWedge p m j) := by
  rw [← threshold p q m]
  exact HighestGrade.exterior (action (D p m)) (base p m) (fun a ↦ (signed a : ℂ))
    base_weight (positives p m) j (fun a ↦ by simp [signed_ne a]) (by ext a; simp [positive_iff])
end

end Upq.Aq.Relative.Wedge
end

section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
namespace Relative
open Rows Wedge ClassicalFPP.LieCochain

section
/-! ## Compact Levi generators and the relative cochains -/

variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {s : Middle e hn hm P.layout} (r : Sorting s)
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}


/-- Matrix units of the three upper compact Levi factors and the
central grading element. -/
inductive Generator (p m : ℕ)
  | left (i j : Fin m)
  | mid (i j : Fin p)
  | right (i j : Fin m)
  | grading

def Generator.mat : Generator p m → Mat p m
  | .left i j => Matrix.single (.inl i) (.inl j) 1
  | .mid i j => Matrix.single (.inr (.inl i)) (.inr (.inl j)) 1
  | .right i j => Matrix.single (.inr (.inr i)) (.inr (.inr j)) 1
  | .grading => D p m

namespace Sorting

def unit (i j : Fin (p+2*m)) (h : P.layout.block (first q i) = P.layout.block (first q j)) :
    P.levi := P.unitAt h

theorem middle (i : Fin p) : (P.layout.block (first q (r.order (.inr (.inl i))))).val = 1 := by
  rw [← r.mid,s.member_val]

def element : Generator p m → P.levi
  | .left i j => unit _ _ (Fin.ext ((r.left i).trans (r.left j).symm))
  | .mid i j => unit _ _ (Fin.ext ((r.middle i).trans (r.middle j).symm))
  | .right i j => unit _ _ (Fin.ext ((r.right i).trans (r.right j).symm))
  | .grading => P.grading

end Sorting

/-- Relative cochains in matrix coordinates. The only quotient directions
are the off-block upper entries. The lower compact group acts on the values. -/
def cochains (V : Representations.{0} P.N.ambientPair) (j : ℕ) :
    Submodule ℂ (Exterior p m j →ₗ[ℂ] V.V) :=
  BalancedTensor.intertwiners (fun a : Generator p m ↦ exteriorAction (action a.mat) j)
    (fun a ↦ V.action (r.element a).val)

abbrev Cochains (V : Representations.{0} P.N.ambientPair) (j : ℕ) := ↥(cochains r V j)

def atDet (V : Representations.{0} P.N.ambientPair) :
    Cochains r V (middle p m) →ₗ[ℂ] V.V :=
  (LinearMap.applyₗ (R := ℂ) (volume p m)).comp (cochains r V (middle p m)).subtype
end

section
/-! ## Concentration of the compact relative cochains -/

variable {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 (-(q:ℤ)) hn hm)}
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}

namespace ProductCoordinates
variable (C : ProductCoordinates X Z) (r : Sorting C.s)

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- A relative cochain is determined by its value on the highest exterior
grade, evaluated at the identity of the enveloping algebra. -/
theorem detected [LinearOrder (Root p m)] {j : ℕ}
    (F : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) j)
    (h : P.ev Z (F.val (topWedge p m j)) = 0) : F = 0 := by
  let a := P.negativeGrading
  let U := P.N.normalizedInflationFunctor.obj Z
  have intertwine {v : Exterior p m j} {z : ℂ}
      (hv : exteriorAction (Wedge.action (D p m)) j v = z • v) :
      (P.N.normalizedCoinductionFunctor.obj Z).action (P.N.stage.ambientPair.inclusion a.tangent) (F.val v) =
        z • F.val v := by
    refine (congrArg (fun t ↦ (P.N.normalizedCoinductionFunctor.obj Z).action t (F.val v)) a.compact).trans ?_
    exact (F.property .grading v).symm.trans ((congrArg F.val hv).trans (map_smul F.val _ _))
  have hg := highest p q m j
  apply Subtype.ext
  suffices hker : ∀ v, v ∈ LinearMap.ker F.val from LinearMap.ext fun v ↦ hker v
  refine hg.2 (LinearMap.ker F.val) ?_ fun _ hz _ hv ↦ ?_
  · exact a.evaluation_detects U _ C.inducing_weight (intertwine hg.1) h
  · exact a.vanishing_below U _ C.inducing_weight hz (intertwine hv)

theorem vanish {j : ℕ} (hj : j ≠ middle p m)
    (F : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) j) : F = 0 := by
  let : LinearOrder (Root p m) := IsWellOrder.linearOrder WellOrderingRel
  apply C.detected r F
  simp [topWedge,HighestGrade.wedge,card_positives,Ne.symm hj]

theorem determined (F : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m))
    (he : P.ev Z (atDet r (P.N.normalizedCoinductionFunctor.obj Z) F) = 0) : F = 0 := by
  let : LinearOrder (Root p m) := IsWellOrder.linearOrder WellOrderingRel
  have hw := volume_action (D p m)
  rw [χ_D,← weight_positive,threshold p q m] at hw
  obtain ⟨c,hc⟩ := (highest p q m (middle p m)).proportional hw
  have hne : c ≠ 0 := by
    rintro rfl
    have hv := value p m
    rw [← hc,zero_smul,map_zero] at hv
    exact zero_ne_one hv
  apply C.detected r F
  change P.ev Z (F.val (volume p m)) = 0 at he
  rw [← hc,map_smul,map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left hne

end ProductCoordinates
end

end Relative
end Upq.Aq
end

end
