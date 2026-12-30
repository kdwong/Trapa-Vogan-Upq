import Upq.Aq.DetShift
import Upq.Aq.Permutation

/-! # The upper determinant after reversing the two directions of motion -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}
open ClassicalFPP
variable {G : UnitaryPair p q} {X Y : Representations.{0} G.pair} {D S : Rows} {r : ℤ}

theorem Coeff.reflected_twice (C : Coeff q) : C.reflected.reflected = C := by
  simp only [Coeff.reflected,Fin.rev_rev,neg_neg,sub_sub_cancel]

namespace Twist
variable (T : Twist G X Y 1)

theorem transpose (i j : Index p q) (v : Y.V) :
    T.e (Minor.transpose (G.units Y) i j v) =
      Minor.remove (Minor.transpose (G.units X)) i j (T.e v) := by
  simp only [Minor.transpose,LinearMap.neg_apply,map_neg,T.units,Equiv.apply_eq_iff_eq,
    Minor.remove,LinearMap.sub_apply,Int.cast_one]
  by_cases h : i = j
  · subst j
    simp [sub_eq_add_neg,add_comm]
  · simp [h,Ne.symm h]

theorem quad_map (z : ℝ) (a b : Fin q) (v : Y.V) :
    T.e (quad (Minor.transpose (G.units Y)) z a b v) =
      quad (Minor.remove (Minor.transpose (G.units X))) z a b (T.e v) := by
  simp only [quad,Axes.D,CB,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,Module.End.mul_apply,map_sub,map_add,map_sum,map_smul,T.transpose]
  split <;> simp

theorem reach (x : X.V) (h : Minor.Character (Minor.transpose (G.units X)) x) :
    T.e.symm x ∈ G.upperInvariants Y := by
  intro i j
  apply T.e.injective
  have he := h j i
  change -G.units X (.inl i) (.inl j) x = if j = i then x else 0 at he
  rw [map_zero,T.units,LinearEquiv.apply_symm_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true] at he
    simpa using (neg_eq_iff_add_eq_zero.mp he)
  · simp [hij,Ne.symm hij] at he ⊢
    exact he

theorem poly (z : ℝ) (a b : Fin q) (v : ((W G Y).adjust (origin p q-t*2+2)).V) :
    T.e (((W G Y).adjust (origin p q-t*2+2)).reflected.P ((origin p q-t:ℤ)+z) a b v).val =
      quad (Minor.remove (Minor.transpose (G.units X))) (1-z) a b (T.e v.val) := by
  rw [← T.quad_map,Minor.transpose_quad (G.matrix_units Y) v.property]
  change T.e (quad (G.units Y)
    (offset p q - (1-q-(((origin p q-t:ℤ):ℝ)+z)+((origin p q-t*2+2:ℤ):ℝ)/2)) b.rev a.rev v.val) = _
  rw [show offset p q - (1-q-(((origin p q-t:ℤ):ℝ)+z)+((origin p q-t*2+2:ℤ):ℝ)/2) =
    p-(1-z) by unfold offset origin; push_cast; ring]

end Twist

/-! ## Passage through a determinant character -/

namespace Twist

def detSpace (T : Twist G X Y 1) (hc : Y.IsHarishChandra) (hi : Y.IsIrreducible)
    (U : Realization A ((W G X).adjust (origin p q-t*2)).reflected
      (Minor.transpose (G.units X)) (origin p q-t))
    (hU : U.ι = incl G X (origin p q-t*2)) :
    DetSpace U ((W G Y).adjust (origin p q-t*2+2)).reflected where
  r := -(origin p q-t*2)
  j := T.e.toLinearMap.comp (incl G Y (origin p q-t*2+2))
  inj := T.e.injective.comp Subtype.val_injective
  reach := by
    intro v hv
    exact ⟨⟨T.e.symm v,T.reach v hv⟩,T.e.apply_symm_apply v⟩
  old := by
    intro a b v
    rw [hU]
    let r := origin p q-t*2
    change -G.units X (.inr b.rev) (.inr a.rev) v.val =
      -(G.units X (.inr b.rev) (.inr a.rev) v.val -
        (if b.rev = a.rev then (r:ℂ) else 0) • v.val) +
        (if a = b then ((-r:ℤ):ℂ) else 0) • v.val
    simp only [Fin.rev_injective.eq_iff,@eq_comm _ b a,Int.cast_neg]
    split <;> module
  lower := by
    intro a b v
    let r := origin p q-t*2
    change T.e (-(G.units Y (.inr b.rev) (.inr a.rev) v.val -
        (if b.rev = a.rev then ((r+2:ℤ):ℂ) else 0) • v.val)) =
      -G.units X (.inr b.rev) (.inr a.rev) (T.e v.val) +
        (if a = b then 1-((-r:ℤ):ℂ) else 0) • T.e v.val
    simp only [map_neg,map_sub,map_smul,T.units,Sum.inr.injEq,Fin.rev_injective.eq_iff,@eq_comm _ b a]
    split <;> push_cast <;> module
  poly := fun z a b ↦ T.poly z a b
  simple := fun hn ↦ (((W G Y).adjustment (origin p q-t*2+2)).simple (Aq.simple hc hi hn)).reflect

end Twist

theorem reflected_realization (hx : Represents G X S (origin p q-t*2))
    (ha : A.Presents (dual S)) (hu : X.IsUnitarizable G.context.conjugation) :
    ∃ U : Realization A ((W G X).adjust (origin p q-t*2)).reflected
      (Minor.transpose (G.units X)) (origin p q-t), U.ι = incl G X (origin p q-t*2) := by
  have hb := ha.reflect
  rw [dual_dual] at hb
  obtain ⟨C⟩ := hx.2 _ hb
  obtain ⟨F,hF⟩ := unitary_realization hb C hu
  have he : ∃ U : Realization A.reflected.reflected ((W G X).adjust (origin p q-t*2)).reflected
      (Minor.transpose (G.units X)) (origin p q-t), U.ι = incl G X (origin p q-t*2) :=
    ⟨F.reflect,hF⟩
  rwa [Order.reflected_twice] at he

section
/-! ## The coefficient identity in the return of a column (Lemma 27.6) -/

open Opposition

theorem step_count {z : ℤ} (hm : Step D t z S) : D.card = S.card := by
  obtain ⟨_,hk,_⟩ := hm
  obtain ⟨_,F,B,hf,hb,_⟩ := hk.alignment
  exact (F.card _ hf).trans (B.card _ hb).symm

theorem Represents.backward (hx : Represents G X S (origin p q-(t+1)*2))
    (hu : X.IsUnitarizable G.context.conjugation)
    (hc : Y.IsHarishChandra) (hi : Y.IsIrreducible) (T : Twist G X Y 1)
    {z : ℤ} (hr : origin p q = t-z) (hs : Step D t z S)
    (hp : Opposition.positive S) (ht : polynomial (dual S) (-(z+1))) :
    Represents G Y D (origin p q-t*2) := by
  obtain ⟨d,hd,he⟩ := hs.inverse
  have hD := (step_count hs).trans hx.1
  have hd' : d = p := by
    simp only [stopLabel,dual_card,hx.1] at he
    unfold origin at hr
    omega
  subst d
  refine ⟨hD,fun B hb ↦ ?_⟩
  obtain ⟨A,F,ha,hf,⟨π,hπ⟩,⟨J⟩⟩ := hd.align_target hb.reflect
  obtain ⟨U,hU⟩ := reflected_realization hx ha hu
  have W' := T.detSpace hc hi U hU
  obtain ⟨K⟩ := J.shift ha hf
  have et : -(z+1) = origin p q-(t+1) := by omega
  rw [et] at ht K
  obtain ⟨C⟩ := W'.correspondence ha hf ((dual_positive _).mpr hp) ht K
  have V := C.reflect
  rw [Coeff.reflected_twice,show origin p q-(t+1)*2+2 = origin p q-t*2 by omega] at V
  obtain ⟨σ,hσ⟩ := Order.reflect_relabel hπ
  rw [Order.reflected_twice] at hσ
  exact Permuting.relabel_W hσ V
end

end Upq.Aq

end
