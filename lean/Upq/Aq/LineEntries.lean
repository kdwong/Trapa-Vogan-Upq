import Upq.Aq.BlockRho
import Upq.Aq.ScalarTwist

/-! # Numbering the coordinates from the last block to the first -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {J : Columns} {G : UnitaryPair p q}

namespace Layout
variable (d : Layout J p q)

include d in
theorem rank_total : rank J = p + q := d.signature.rank_eq

theorem later_bound {i j : Fin J.length} (h : i < j) :
    rank (J.drop (j.val+1)) + J[j].size ≤ rank (J.drop (i.val+1)) := by
  rw [← after,← after]
  have he : J[j].size = ∑ k : Fin J.length, if k = j then J[k].size else 0 := by simp
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  split_ifs <;> omega

structure Numbering where
  number : ∀ k : Fin J.length, d.fiber k ≃ Fin J[k].size

def numbered : d.Numbering where
  number k := Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans (d.block_count k))

namespace Numbering
variable {d} (T : d.Numbering)

def index (a : Fin (p+q)) : ℕ := (T.number (d.block a) ⟨a,rfl⟩).val

theorem index_eq {a : Fin (p+q)} {k} (h : d.block a = k) :
    T.index a = (T.number k ⟨a,h⟩).val := by subst k; rfl

theorem index_lt (a : Fin (p+q)) : T.index a < J[d.block a].size :=
  (T.number (d.block a) ⟨a,rfl⟩).isLt

def place (a : Fin (p+q)) : Fin (p+q) :=
  ⟨rank (J.drop ((d.block a).val+1)) + T.index a,by
    have := rank_at J (d.block a)
    have := T.index_lt a
    have := d.rank_total
    omega⟩

theorem place_lt {a b : Fin (p+q)} (h : d.block a < d.block b) :
    T.place b < T.place a := by
  have := later_bound h
  have := T.index_lt b
  simp only [place,Fin.mk_lt_mk]
  omega

theorem injective : Function.Injective T.place := by
  intro a b he
  rcases lt_trichotomy (d.block a) (d.block b) with hl|h|hg
  · exact False.elim ((T.place_lt hl).ne' he)
  · have hx := congrArg Fin.val he
    simp only [place,h,add_right_inj] at hx
    rw [T.index_eq h] at hx
    exact congrArg Subtype.val ((T.number (d.block b)).injective
      (Fin.ext (show (T.number (d.block b) ⟨a,h⟩).val =
        (T.number (d.block b) ⟨b,rfl⟩).val from hx)))
  exact False.elim ((T.place_lt hg).ne he)

def order : Equiv.Perm (Fin (p+q)) :=
  (Equiv.ofBijective T.place ⟨T.injective,Finite.injective_iff_surjective.mp T.injective⟩).symm

theorem place_order (i) : T.place (T.order i) = i := T.order.symm_apply_apply i

theorem position (i) :
    rank (J.drop ((d.block (T.order i)).val+1)) + T.index (T.order i) = i.val :=
  congrArg Fin.val (T.place_order i)

theorem antitone : Antitone (d.block ∘ T.order) := by
  intro a b h
  by_contra! hl
  have ht := T.place_lt hl
  rw [T.place_order,T.place_order] at ht
  exact (not_lt.mpr h) ht

end Numbering
end Layout

/-! ## The strings of the determinant characters -/

namespace Layout
theorem coe_ofFn {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f : Multiset ℤ) = ∑ i, ({f i} : Multiset ℤ) := by
  rw [← Multiset.sum_map_singleton (List.ofFn f : Multiset ℤ),Multiset.map_coe,
    Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
  rfl

theorem coe_range (f : ℕ → ℤ) (n : ℕ) :
    (Multiset.range n).map f = ∑ i : Fin n, ({f i.val} : Multiset ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ({f i} : Multiset ℤ)),
    ← Multiset.sum_map_singleton ((Multiset.range n).map f),Multiset.map_map]
  rfl

theorem entries_sum (J : Columns) : entries J = ∑ i : Fin J.length, J[i].entries := by
  induction J with
  | nil => simp [entries]
  | cons c J ih =>
    simp only [List.length_cons,entries,Fin.sum_univ_succ]
    simp [ih]

namespace Numbering
variable {d : Layout J p q} (T : d.Numbering)

def label (a : Fin (p+q)) : ℤ := J[d.block a].high - T.index a

theorem labels (k : Fin J.length) :
    ∑ a : d.fiber k, ({T.label a.val} : Multiset ℤ) = J[k].entries := by
  rw [Column.entries,coe_range]
  refine Fintype.sum_equiv ((T.number k).trans Fin.revPerm) _ _ fun a ↦ ?_
  have he : T.index a.val = (T.number k a).val := T.index_eq a.property
  unfold label
  rw [he]
  simp only [a.property,Column.high,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
  congr 1
  have := (T.number k a).isLt
  omega

theorem label_sum (g : Fin (p+q) → ℤ) :
    (List.ofFn (g ∘ T.order) : Multiset ℤ) =
      ∑ k, ∑ a : d.fiber k, ({g a.val} : Multiset ℤ) := by
  rw [coe_ofFn,Fintype.sum_fiberwise d.block (fun i ↦ ({g i} : Multiset ℤ))]
  exact Equiv.sum_comp T.order (fun i ↦ ({g i} : Multiset ℤ))

theorem row : (List.ofFn (T.label ∘ T.order) : Multiset ℤ) = entries J := by
  rw [T.label_sum,entries_sum]
  exact sum_congr rfl fun i _ ↦ T.labels i

theorem label_weight (i : Fin (p+q)) :
    T.label (T.order i) + 1 - (↑(p+q) : ℤ) + i.val =
      exponent J (d.block (T.order i)) + detWeight J (d.block (T.order i)) := by
  have := T.position i
  have := rank_at J (d.block (T.order i))
  have := d.rank_total
  unfold label Column.high exponent detWeight
  omega

end Numbering
end Layout

namespace Parabolic
variable (P : Parabolic G J)

/-- The character formula for any derived degree. There is no range
condition on the inducing line. -/
theorem spectrum (Z : Representations.{0} P.pair) (hZ : P.character Z)
    {X : Representations.{0} G.pair} {j : ℕ} (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) :
    Spectrum G X (Upq.Aq.entries J) := by
  let T := P.layout.numbered
  rw [← T.row]
  exact P.spectrum_line hZ e T.order T.antitone _ T.label_weight

end Parabolic

theorem Induces.spectrum {X : Representations.{0} G.pair} (hi : Induces G J X) :
    Spectrum G X (Upq.Aq.entries J) := by
  obtain ⟨P,Z,hZ,⟨e⟩⟩ := hi
  exact P.spectrum Z hZ e

end Upq.Aq

end
