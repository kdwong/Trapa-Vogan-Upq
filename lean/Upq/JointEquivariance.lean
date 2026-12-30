import Upq.JointLowerings

/-! # Equivariance of each order of lowering -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.JointFace
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c) (hm : M.Rational)
include hm

theorem oneR_left (q : N.Bundle) : (F.oneR.flip q) ∈ L.intertwiners (S.leftBlock M).T := by
  rintro ⟨i,j⟩ u
  symm
  apply Space.contraction_move (D := (S.rightBlock M).down) (L := N) (f := F.f u)
    (g := F.f (L.E i j u))
  intro k v
  rw [S.left_moves hm]
  exact congrArg _ (F.initial_left v (i,j) u).symm

theorem oneL_right (p : L.Bundle) : (F.oneL p) ∈ N.intertwiners (S.rightBlock M).T := by
  rintro ⟨k,l⟩ v
  symm
  apply Space.contraction_move (D := (S.leftBlock M).down) (L := L) (f := F.f.flip v)
    (g := F.f.flip (N.E k l v))
  intro i u
  rw [S.right_moves hm]
  exact congrArg _ (F.initial_right u (k,l) v).symm

theorem twoL_left (q : N.Bundle) :
    (F.twoL.flip q) ∈ L.defining.intertwiners (S.leftBlock M).T :=
  (S.left_relations hm).tensor (F.oneR_left hm q)
theorem twoR_right (p : L.Bundle) :
    (F.twoR p) ∈ N.defining.intertwiners (S.rightBlock M).T :=
  (S.right_relations hm).tensor (F.oneL_right hm p)

theorem twoR_left (q : N.Bundle) :
    (F.twoR.flip q) ∈ L.defining.intertwiners (S.leftBlock M).T := by
  rintro ⟨i,j⟩ p
  symm
  apply Space.contraction_move (D := (S.rightBlock M).down) (L := N) (f := F.oneL p)
    (g := F.oneL (L.defining.E i j p))
  intro k v
  rw [S.left_moves hm]
  exact congrArg _ ((S.left_relations hm).tensor (F.initial_left v) (i,j) p).symm

theorem twoL_right (p : L.Bundle) :
    (F.twoL p) ∈ N.defining.intertwiners (S.rightBlock M).T := by
  rintro ⟨k,l⟩ q
  symm
  apply Space.contraction_move (D := (S.leftBlock M).down) (L := L) (f := F.oneR.flip q)
    (g := F.oneR.flip (N.defining.E k l q))
  intro i u
  rw [S.right_moves hm]
  exact congrArg _ ((S.right_relations hm).tensor (F.initial_right u) (k,l) q).symm

theorem higher_left (q : N.Bundle) (u : L.V) :
    (S.leftBlock M).H (F.oneR.flip q u) = ((-c+1:ℤ):ℂ) • F.oneR.flip q u := by
  have h := (S.right_relations hm).level (F.level_right u) q
  change M.E S.mark S.mark (F.oneR u q) = _ • F.oneR u q at h
  change -M.E S.mark S.mark (F.oneR u q) = _ • F.oneR u q
  rw [h,show -c+1 = -(c-1) by omega,Int.cast_neg,neg_smul]

theorem higher_right (p : L.Bundle) (v : N.V) :
    (S.rightBlock M).H (F.oneL p v) = ((c+1:ℤ):ℂ) • F.oneL p v := by
  have h := (S.left_relations hm).level (F.level_left v) p
  change -M.E S.mark S.mark (F.oneL p v) = _ • F.oneL p v at h
  change M.E S.mark S.mark (F.oneL p v) = _
  rw [neg_eq_iff_eq_neg.mp h,show -c-1 = -(c+1) by omega,Int.cast_neg,neg_smul,neg_neg]

theorem twoL_level (p : L.Bundle) (q : N.Bundle) :
    M.E S.mark S.mark (F.twoL p q) = (c:ℂ) • F.twoL p q := by
  have h := (S.left_relations hm).level (F.higher_left hm q) p
  rw [add_sub_cancel_right,Int.cast_neg,neg_smul] at h
  exact neg_injective h
theorem twoR_level (p : L.Bundle) (q : N.Bundle) :
    M.E S.mark S.mark (F.twoR p q) = (c:ℂ) • F.twoR p q := by
  have h := (S.right_relations hm).level (F.higher_right hm p) q
  rw [add_sub_cancel_right] at h
  exact h

end Upq.Angular.JointFace
