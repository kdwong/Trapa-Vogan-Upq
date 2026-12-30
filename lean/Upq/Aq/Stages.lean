import Upq.Aq.ConsecutiveStage
import ClassicalFPP.RightDerivedShortExact

/-! # Induction in stages in integral coordinates

A consecutive group of blocks is placed at the origin of the smaller
group by subtracting the rank of the suffix. The rank, middle degree
and determinant exponents are checked before transitivity is applied.
-/

noncomputable section
open CategoryTheory ClassicalFPP

namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n r s : ℕ} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair} {J : Columns}

def surround (m n : ℕ) (ha : 0 < m+n) (e : ℤ) (J : Columns) : Columns :=
  [outside m n ha (e + ↑(rank J + (m+n)))] ++ shift (↑(m+n : ℕ)) J ++
    [outside m n ha (-e)]

theorem Insertion.nontrivial {U V : Columns} {hn : 0 < p+q}
    (h : Insertion U V hn G H X Y) (hy : Nontrivial Y.V) : Nontrivial X.V := by
  obtain ⟨P,Z,⟨_,f,_⟩,⟨e⟩⟩ := h
  by_contra! hx
  have hz := (zero_iff Z).mpr f.symm.injective.subsingleton
  let := HasDerivedCategory.standard (Representations.{0} P.N.ambientPair)
  let := HasDerivedCategory.standard (Representations.{0} H.pair)
  let := Representations.enoughInjectives P.N.ambient_bracket
  have hm : Limits.IsZero ((P.N.rightInductionFunctor H.algebraic.preservesBracket P.N.degree).obj Z) := by
    unfold SectionFour.RelativeNormalizedInductionData.rightInductionFunctor Representations.zuckermanDerived
    rw [Functor.comp_obj]
    exact Functor.map_isZero _ (P.N.normalizedCoinductionFunctor.map_isZero hz)
  exact (not_nontrivial_iff_subsingleton.mpr ((zero_iff Y).mp (hm.of_iso e))) hy

theorem insertion_frame (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n) :
    Insertion [outside m n ha (e + ↑(p+q+(m+n)))] [outside m n ha (-e)] hn G H X Y ↔
      ExtendsBy e hn ha G H X Y := Iff.rfl

theorem surround_degree (hj : Signature J p q) (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n) :
    degree (surround m n ha e J) = degree (frame p q m n e hn ha) + degree J := by
  simp only [surround,degree_append,degree_shift,frame,degree,upper_append,lower_append,
    upper_shift,lower_shift,upper_cons,lower_cons,upper_nil,lower_nil,outside,hj.1,hj.2]
  ring

theorem surround_iff (G : UnitaryPair p q) (e : ℤ) (hn : 0 < p+q) (ha : 0 < m+n)
    (hr : r = p+2*m) (hs : s = q+2*n) (hj : Signature J p q)
    (had : Admissible J) (hy : Nontrivial Y.V) :
    Induces H (surround m n ha e J) Y ↔
      ∃ X : Representations.{0} G.pair, Nontrivial X.V ∧ Induces G J X ∧ ExtendsBy e hn ha G H X Y := by
  let U := [outside m n ha (e + ↑(p+q+(m+n)))]
  let V := [outside m n ha (-e)]
  have ht : rank V = m+n := by simp [V,outside,Column.size]
  unfold surround
  rw [hj.rank_eq]
  have h := consecutive H G U V hn (by simp [U,V,outside,hr]; omega)
    (by simp [U,V,outside,hs]; omega) (hj.shift (↑(m+n:ℕ))) (had.shift _) Y
  rw [ht,shift_twice,neg_add_cancel,shift_zero] at h
  refine h.trans (exists_congr fun W ↦ ?_)
  constructor
  · rintro ⟨hi,h'⟩
    exact ⟨h'.nontrivial hy,hi,(insertion_frame e hn ha).mp h'⟩
  · rintro ⟨_,hi,h'⟩
    exact ⟨hi,(insertion_frame e hn ha).mpr h'⟩

end Upq.Aq
