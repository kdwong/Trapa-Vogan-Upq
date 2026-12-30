import Upq.JointEquivariance

/-! # The four actions of marked raising operators -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.JointFace
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c) (hm : M.Rational)

theorem K_next {d : ℕ} (U : Space d) (t : ℤ) (p : U.Bundle) :
    U.K (t+1) p = U.K t p + p := by
  rw [Space.K_apply,Space.K_apply,Int.cast_add,Int.cast_one,add_smul,one_smul]
  abel

include hm

theorem raise_oneL (i) (p : L.Bundle) (v : N.V) :
    M.E (S.l i) S.mark (F.oneL p v) = F.f (L.component i (L.K (-c) p)) v :=
  (S.left_relations hm).raise (F.initial_left v) (F.level_left v) (fun j u ↦ F.up_left j u v) i p

theorem raise_oneR (k) (u : L.V) (q : N.Bundle) :
    M.E S.mark (S.r k) (F.oneR u q) = F.f u (N.component k (N.K c q)) :=
  (S.right_relations hm).raise (F.initial_right u) (F.level_right u) (fun j v ↦ F.up_right j u v) k q

theorem vanish_oneR (q : N.Bundle) (i) (u : L.V) :
    (S.leftBlock M).up i (F.oneR.flip q u) = 0 := by
  change (S.leftBlock M).up i (N.contraction (S.rightBlock M).down (F.f u) q) = 0
  rw [N.contraction_sum,map_sum]
  exact sum_eq_zero fun k _ ↦ by rw [S.left_passes hm,F.up_left,map_zero]

theorem vanish_oneL (p : L.Bundle) (k) (v : N.V) :
    (S.rightBlock M).up k (F.oneL p v) = 0 := by
  change (S.rightBlock M).up k (L.contraction (S.leftBlock M).down (F.f.flip v) p) = 0
  rw [L.contraction_sum,map_sum]
  exact sum_eq_zero fun i _ ↦ by rw [S.right_passes hm,flip_apply,F.up_right,map_zero]

theorem left_twoL (i) (p : L.Bundle) (q : N.Bundle) :
    M.E (S.l i) S.mark (F.twoL p q) =
      F.oneR (L.component i (L.K (-c) p + p)) q := by
  rw [← K_next]
  exact (S.left_relations hm).raise (F.oneR_left hm q) (F.higher_left hm q)
    (F.vanish_oneR hm q) i p

theorem right_twoR (k) (p : L.Bundle) (q : N.Bundle) :
    M.E S.mark (S.r k) (F.twoR p q) =
      F.oneL p (N.component k (N.K c q + q)) := by
  rw [← K_next]
  exact (S.right_relations hm).raise (F.oneL_right hm p) (F.higher_right hm p)
    (F.vanish_oneL hm p) k q

theorem left_twoR (i) (p : L.Bundle) (q : N.Bundle) :
    M.E (S.l i) S.mark (F.twoR p q) = F.oneR (L.component i (L.K (-c) p)) q := by
  rw [F.twoR_apply,F.oneR_apply,map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hm.separate (S.lt_r k).ne (S.l_lt i).ne,F.raise_oneL hm]

theorem right_twoL (k) (p : L.Bundle) (q : N.Bundle) :
    M.E S.mark (S.r k) (F.twoL p q) = F.oneL p (N.component k (N.K c q)) := by
  rw [F.twoL_apply,F.oneL_apply,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hm.separate (S.lt_r k).ne' (S.l_lt i).ne',F.raise_oneR hm]

end Upq.Angular.JointFace
