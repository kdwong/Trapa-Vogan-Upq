import Upq.JointFace
import Upq.LoweringRelations

/-! # The two compact root blocks at the marked label -/

noncomputable section
open LinearMap
namespace Upq.Angular.Sides
variable {n a b : ℕ} (S : Sides n a b) (M : Space (n+1))

def leftBlock : RootBlock a M.V where
  T := (M.transposed S.l).E
  H := -M.E S.mark S.mark
  down i := M.E S.mark (S.l i)
  up i := M.E (S.l i) S.mark

def rightBlock : RootBlock b M.V where
  T := (M.subrank S.r).E
  H := M.E S.mark S.mark
  down k := M.E (S.r k) S.mark
  up k := M.E S.mark (S.r k)

variable {M} (hm : M.Rational)
include hm

theorem left_relations : (S.leftBlock M).Relations := by
  constructor
  · intro i j k u
    have e := sub_eq_iff_eq_add.mp (hm.bracket (S.l j) (S.l i) S.mark (S.l k) u)
    simp only [if_neg (S.l_lt i).ne,S.l_anti.injective.eq_iff,zero_sub] at e
    change -M.E (S.l j) (S.l i) (M.E S.mark (S.l k) u) = _
    rw [e,neg_add,neg_neg]
    exact congrArg (_ + ·) (map_neg (M.E S.mark (S.l k)) _).symm
  · intro k u
    have e := sub_eq_iff_eq_add.mp (hm.bracket S.mark S.mark S.mark (S.l k) u)
    rw [if_pos rfl,if_neg (S.l_lt k).ne',sub_zero] at e
    simp only [leftBlock,LinearMap.neg_apply,e,map_neg]
    abel
  · intro i j u
    have e := sub_eq_iff_eq_add.mp (hm.bracket (S.l i) S.mark S.mark (S.l j) u)
    simp only [ite_true,S.l_anti.injective.eq_iff] at e
    simp only [leftBlock,LinearMap.neg_apply,e]
    split <;> abel

theorem right_relations : (S.rightBlock M).Relations := by
  constructor
  · intro i j k u
    have e := sub_eq_iff_eq_add.mp (hm.bracket (S.r i) (S.r j) (S.r k) S.mark u)
    simp only [if_neg (S.lt_r i).ne',S.r_mono.injective.eq_iff,sub_zero] at e
    exact e
  · intro k u
    have e := sub_eq_iff_eq_add.mp (hm.bracket S.mark S.mark (S.r k) S.mark u)
    rw [if_neg (S.lt_r k).ne,if_pos rfl] at e
    change M.E S.mark S.mark (M.E (S.r k) S.mark u) = M.E (S.r k) S.mark (M.E S.mark S.mark u) - M.E (S.r k) S.mark u
    rw [e]
    abel
  · intro i j u
    have e := sub_eq_iff_eq_add.mp (hm.bracket S.mark (S.r i) (S.r j) S.mark u)
    simp only [ite_true,S.r_mono.injective.eq_iff] at e
    exact e

theorem left_moves (i j k) (v : M.V) :
    (S.leftBlock M).T i j ((S.rightBlock M).down k v) =
    (S.rightBlock M).down k ((S.leftBlock M).T i j v) := by
  simp only [leftBlock,rightBlock,LinearMap.neg_apply,map_neg,
    hm.separate (S.lr i k).ne (S.l_lt j).ne]

theorem right_moves (k l i) (v : M.V) :
    (S.rightBlock M).T k l ((S.leftBlock M).down i v) =
    (S.leftBlock M).down i ((S.rightBlock M).T k l v) :=
  hm.separate (S.lt_r l).ne' (S.lr i k).ne' _

theorem left_passes (i k) (v : M.V) :
    (S.leftBlock M).up i ((S.rightBlock M).down k v) =
    (S.rightBlock M).down k ((S.leftBlock M).up i v) :=
  hm.separate (S.lt_r k).ne (S.l_lt i).ne _

theorem right_passes (k i) (v : M.V) :
    (S.rightBlock M).up k ((S.leftBlock M).down i v) =
    (S.leftBlock M).down i ((S.rightBlock M).up k v) :=
  hm.separate (S.lt_r k).ne' (S.l_lt i).ne' _

end Upq.Angular.Sides
