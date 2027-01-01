import Upq.Aq.SplitUnits
import Upq.Aq.TriangularCoefficient

/-! # Triangularity of the coefficient on the inducing line -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
open Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)
  {Z : Representations.{0} Q.leviPair}

variable {W : Representations.{0} Q.borelPair} {f : Z.V →ₗ[ℂ] W.V}
  {b : (coind Q Z).V →ₗ[ℂ] Z.V} {i j : Fin (p+q)}

private theorem value_unit (hx : splitUnit Q i j ∈ Q.borel) :
    borelValue Q c ⟨_,hx⟩ =
      if i = j then (D.differential c (Q.order i) : ℂ) else 0 := by
  simp only [borelValue,split_unit,Matrix.single_apply]
  by_cases hij : i = j
  · subst j; simp
  rw [if_neg hij]
  exact sum_eq_zero fun k _ ↦ by
    rw [if_neg (show ¬(i = k ∧ j = k) from fun he ↦ hij (he.1.trans he.2.symm)),mul_zero]

private theorem eval_inner (h : D.Standard)
    (hb : Evaluation Q (Z := Z) b) (hf : ∀ (x : Q.borel) v,
      f (Z.action (LieSubalgebra.inclusion Q.borel_le x) v) = borelValue Q c x • f v)
    (hx : splitUnit Q i j ∈ Q.borel) (v : (coind Q Z).V) :
    f (b ((coind Q Z).action (splitUnit Q i j) v)) =
      (if i = j then (D.differential c (Q.order i) : ℂ) + D.trace (Q.order i).1 else 0) • f (b v) := by
  let x : Q.borel := ⟨_,hx⟩
  let y := LieSubalgebra.inclusion Q.borel_le x
  let a := LieSubalgebra.inclusion Q.levi_le y
  have e := hb a v
  rw [show Q.projection a = y from project Q y,show a.val = splitUnit Q i j from rfl] at e
  rw [e,map_add,map_smul,show f (Z.action y (b v)) = _ from hf x (b v),← add_smul]
  rw [show borelValue Q c x = _ from value_unit Q hx,
    show LinearMap.trace ℂ Q.radical (Q.radicalAction a) = _ from unit_trace Q h i j _]
  split <;> simp

private theorem eval_outer (h : D.Standard)
    (hb : Evaluation Q (Z := Z) b) (hij : (Q.order j).1 < (Q.order i).1)
    (v : (coind Q Z).V) : b ((coind Q Z).action (splitUnit Q i j) v) = 0 := by
  have hx := unit_radical Q hij
  have ha : splitUnit Q i j ∈ Q.parabolic := by
    rw [Q.parabolic_entries]
    exact fun a b hab ↦ (Q.radical_entries _).mp hx a b hab.not_gt
  have he := hb ⟨_,ha⟩ v
  rw [(is_radical Q _).mp hx,unit_trace Q h i j ha,
    if_neg (show i ≠ j by rintro rfl; exact lt_irrefl _ hij),zero_smul,map_zero,
    LinearMap.zero_apply,zero_add] at he
  exact he

variable {σ : Equiv.Perm (Fin (p+q))}

theorem nilpotent (h : D.Standard)
    (hb : Evaluation Q (Z := Z) b) (hf : ∀ (x : Q.borel) v,
      f (Z.action (LieSubalgebra.inclusion Q.borel_le x) v) = borelValue Q c x • f v)
    (ho : D.Ordered (σ.trans Q.order)) (hij : j < i) (v : (coind Q Z).V) :
    f (b ((coind Q Z).action (splitUnit Q (σ i) (σ j)) v)) = 0 := by
  rcases ho.lower hij with he|⟨he,hl⟩
  · rw [eval_outer Q h hb (i := σ i) (j := σ j) he,map_zero]
  rw [eval_inner Q h hb hf (unit_borel Q he hl.le),if_neg (σ.injective.ne hij.ne'),zero_smul]

theorem semisimple (h : D.Standard)
    (hb : Evaluation Q (Z := Z) b) (hf : ∀ (x : Q.borel) v,
      f (Z.action (LieSubalgebra.inclusion Q.borel_le x) v) = borelValue Q c x • f v)
    (ho : D.Ordered (σ.trans Q.order)) (i : Fin (p+q)) (v : (coind Q Z).V) :
    f (b ((coind Q Z).action (splitUnit Q (σ i) (σ i)) v)) =
      (((D.lambda (Q.order (σ i)).1 + c.apply (D.radial (Q.order (σ i))) : ℝ) : ℂ) -
        SectionFour.matrixStandardRho (p+q) i) • f (b v) := by
  rw [eval_inner Q h hb hf (unit_borel Q rfl le_rfl),if_pos rfl]
  apply congrArg (· • f (b v))
  have e := congrArg (fun x : ℝ ↦ (x : ℂ)) (ho.diagonal c i)
  simp only [Equiv.trans_apply,rho,SectionFour.matrixStandardRho] at e ⊢
  push_cast at e ⊢
  exact e

end Upq.Aq.Vogan.Data
end
