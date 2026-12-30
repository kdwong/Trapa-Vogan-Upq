import Upq.SignedMap
import Upq.GeneratedComparison

/-! # Highest weight equations on an initial block of inducing positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A : Order n} {D : Rows} {L M : Space n}
variable {g : ℕ} {a b : ℤ} {u v : Weight n} {x : L.Bundle} {i j p q : Fin n}


/-- A label belongs to the first g positions of the inducing order. -/
def initialLabel (A : Order n) (g : ℕ) (i : Fin n) : Prop := (A.σ.symm i).val < g

theorem initial_of_earlier (hj : A.initialLabel g j) (he : A.earlier i j) :
    A.initialLabel g i := lt_trans he hj

def successive (A : Order n) (g : ℕ) (u : Weight n) (a : ℤ) : Prop :=
  ∀ i, A.initialLabel g i → u i = a + (A.σ.symm i).val

def blockHighest (A : Order n) (g : ℕ) (L : Space n) (x : L.V) : Prop :=
  ∀ p q, A.initialLabel g q → A.earlier p q → L.E p q x = 0

theorem blockHighest.component (h : A.blockHighest g L.defining x)
    (hq : A.initialLabel g q) (hp : A.earlier p q) (i : Fin n) :
    L.E p q (L.component i x) = -(if p = i then L.component q x else 0) := by
  have he := congrArg (L.component i) (h p q hq hp)
  rw [L.defining_apply,map_zero] at he
  exact add_eq_zero_iff_eq_neg.mp he

theorem card_before (A : Order n) (i : Fin n) :
    #{j | A.earlier j i} = (A.σ.symm i).val := by
  have he : (univ.filter fun j ↦ A.earlier j i) = (Iio (A.σ.symm i)).map A.σ.toEmbedding := by
    ext j
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ j),Finset.mem_map_equiv,Finset.mem_Iio]
    rfl
  rw [he,card_map,Fin.card_Iio]

theorem block_scalar (hu : A.successive g u a) (h : A.blockHighest g L.defining x)
    (hi : A.initialLabel g i) (z : ℝ) :
    L.component i (A.down L u z x) = ((z:ℂ)-a) • L.component i x := by
  rw [down_apply,hu i hi,← sum_filter]
  have he : ∑ j with A.earlier j i, L.E j i (L.component j x) =
      ∑ _j with A.earlier _j i, -L.component i x := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [h.component hi (mem_filter.mp hj).2,if_pos rfl]
  rw [he,sum_const,card_before,← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

end Upq.Angular.Order
