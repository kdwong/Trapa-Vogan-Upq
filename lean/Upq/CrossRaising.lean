import Upq.JointRaising

/-! # Raising between the two intervals -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.JointFace
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c) (hm : M.Rational)
include hm

theorem cross_oneL (i k) (p : L.Bundle) (v : N.V) :
    M.E (S.l i) (S.r k) (F.oneL p v) = 0 := by
  rw [oneL_apply,map_sum]
  apply sum_eq_zero
  intro j _
  have hu := F.mem (L.component j p) v
  rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.lt_r k).ne',
    Sides.face_cross hm hu,hu.2.2,map_zero]
  simp

theorem cross_oneR (i k) (u : L.V) (q : N.Bundle) :
    M.E (S.l i) (S.r k) (F.oneR u q) = 0 := by
  rw [oneR_apply,map_sum]
  apply sum_eq_zero
  intro j _
  have hu := F.mem u (N.component j q)
  rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.l_lt i).ne,
    Sides.face_cross hm hu,hu.2.1,map_zero]
  simp

theorem cross_twoL (i k) (p : L.Bundle) (q : N.Bundle) :
    M.E (S.l i) (S.r k) (F.twoL p q) = -F.f (L.component i p) (N.component k (N.K c q)) := by
  rw [twoL_apply,map_sum,sum_eq_single i]
  · rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.lt_r k).ne',if_pos rfl,
      F.cross_oneR hm,map_zero,add_zero,zero_sub,F.raise_oneR hm]
  · intro j _ hj
    rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.lt_r k).ne',
      if_neg (S.l_anti.injective.ne hj.symm),F.cross_oneR hm,map_zero,add_zero,sub_zero]
  · simp

theorem cross_twoR (i k) (p : L.Bundle) (q : N.Bundle) :
    M.E (S.l i) (S.r k) (F.twoR p q) = F.f (L.component i (L.K (-c) p)) (N.component k q) := by
  rw [twoR_apply,map_sum,sum_eq_single k]
  · rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.l_lt i).ne,if_pos rfl,
      F.cross_oneL hm,map_zero,add_zero,sub_zero,F.raise_oneL hm]
  · intro j _ hj
    rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.l_lt i).ne,
      if_neg (S.r_mono.injective.ne hj.symm),F.cross_oneL hm,map_zero,add_zero,sub_zero]
  · simp

theorem direct_single (i k) (u : L.V) (v : N.V) :
    -F.twoL (L.insertAt i u) (N.insertAt k v) + F.twoR (L.insertAt i u) (N.insertAt k v) =
      M.E (S.r k) (S.l i) (F.f u v) := by
  rw [twoL_single,twoR_single]
  have hl : F.oneL (L.insertAt i u) v = M.E S.mark (S.l i) (F.f u v) :=
    L.contraction_single (S.leftBlock M).down (F.f.flip v) i u
  have hr : F.oneR u (N.insertAt k v) = M.E (S.r k) S.mark (F.f u v) :=
    N.contraction_single (S.rightBlock M).down (F.f u) k v
  rw [hl,hr,add_comm (-M.E _ _ _),← sub_eq_add_neg,hm.bracket,if_pos rfl,if_neg (S.lr i k).ne',sub_zero]

end Upq.Angular.JointFace
