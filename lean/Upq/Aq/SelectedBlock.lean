import Upq.Aq.MarkedRows
import Upq.Aq.ReverseChain
import Upq.RowMatching
import Upq.RelabelPolynomial
import Upq.GeneratedHighest

/-! # Simultaneous angular orders for the source and target of a shift -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
variable {I J : Indices d n} {x : (L.power d).V}

section
namespace Order

structure Alignment (A B : Order n) (a : ℤ) (d : ℕ) where
  I : Indices d n
  u : Weight n
  v : Weight n
  marks : Marked I a u v
  old : A.Endpoints u v
  new : B.Endpoints (increased I u) v

theorem Alignment.angle (h : Alignment A B a d) :
    B.γ = increased h.I A.γ := by
  rw [← h.old.sum,← h.new.sum]
  funext i
  simp only [increased,Pi.add_apply]
  omega

theorem Endpoints.prepend_slot (h : A.Endpoints u v) (k : Fin (n+1)) (a c : ℤ) :
    (A.prepend (slot (a+c) a) k).Endpoints (frontWeight u a) (frontWeight v c) := by
  intro i
  induction i using Fin.cases
  · simp [slot,pair]; omega
  · simpa only [front_old,prepend_old] using h _

theorem Endpoints.prepend_pass (h : A.Endpoints u v) (k : Fin (n+1)) (r : Row) :
    (A.prepend r k).Endpoints (frontWeight u r.u) (frontWeight v r.v) := by
  intro i
  induction i using Fin.cases
  · simp
  · simpa only [front_old,prepend_old] using h _

theorem Alignment.take (h : Alignment A B (a+1) d) (b : ℤ) (k l : Fin (n+1)) :
    Nonempty (Alignment (A.prepend (slot b a) k) (B.prepend (slot (b+1) (a+1)) l) a d) := by
  refine ⟨⟨skipFirst h.I,frontWeight h.u a,frontWeight h.v (b-a),h.marks.skip _,?_,?_⟩⟩
  · simpa only [show a + (b-a) = b by omega] using h.old.prepend_slot k a (b-a)
  · rw [increased_skip h.marks.ordered]
    simpa only [show a+1 + (b-a) = b+1 by omega] using h.new.prepend_slot l (a+1) (b-a)

theorem Alignment.pass (h : Alignment A B a d) (r : Row) (hn : slot r.γ a ≠ r)
    (k l : Fin (n+1)) :
    Nonempty (Alignment (A.prepend r k) (B.prepend r l) a (d+1)) := by
  have he : r.u ≠ a ∧ r.v ≠ a := not_or.mp (fun he ↦ hn ((slot_eq rfl).mpr he).symm)
  have hm := h.marks.keep he.1 he.2
  refine ⟨⟨keepFirst h.I,frontWeight h.u r.u,frontWeight h.v r.v,hm,h.old.prepend_pass _ _,?_⟩⟩
  rw [increased_keep h.marks.ordered hm.ordered]
  exact h.new.prepend_pass _ _

theorem Presents.cons_top (ha : A.Presents D) {r : Row} (hb : AtMost r.γ D) :
    ∃ k, (A.prepend r k).Presents (r ::ₘ D) := by
  apply A.prepend_sorted r ha
  intro i
  exact hb _ (ha.1 ▸ A.mem_rows i)

end Order

open Multiset
theorem Chain.alignment (h : Chain D a R d) :
    ∃ n, ∃ A B : Order n, A.Presents D ∧ B.Presents R ∧ Nonempty (Order.Alignment A B a d) := by
  induction h with
  | nil a =>
    obtain ⟨A,ha⟩ := presentation 0
    refine ⟨0,A,A,ha,ha,⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,⟨?_,?_,?_⟩,?_,?_⟩⟩⟩ <;>
      intro i <;> exact Fin.elim0 i
  | @take D R a b r hb hh ih =>
    obtain ⟨n,A,B,ha,hs,⟨H⟩⟩ := ih
    obtain ⟨k,hk⟩ := ha.cons_top (r := slot b a) (by rwa [slot_γ])
    obtain ⟨l,hl⟩ := hs.cons_top (r := slot (b+1) (a+1)) (by rw [slot_γ]; exact hh.angular hb)
    exact ⟨_,_,_,hk,hl,H.take b k l⟩
  | @pass D R v a r hb hn hh ih =>
    obtain ⟨n,A,B,ha,hs,⟨H⟩⟩ := ih
    obtain ⟨he,hf⟩ := not_or.mp (mt Multiset.mem_cons.mpr hn)
    obtain ⟨k,hk⟩ := ha.cons_top hb
    obtain ⟨l,hl⟩ := hs.cons_top (r := v) (hh.angular_no hb hf)
    exact ⟨_,_,_,hk,hl,H.pass v he k l⟩
end

/-! ## The inducing order with selected rows first -/

namespace Order

theorem Presents.relabel_into (ha : A.Presents D) (hb : B.Presents D) :
    ∃ σ π, (B.reorder σ).Presents D ∧ A.Relabel (B.reorder σ) π := by
  obtain ⟨π,hπ⟩ := match_rows (f := A.row) (g := B.row) (ha.1.trans hb.1.symm)
  refine ⟨π * A.σ,π,⟨hb.1,hb.2.1,?_⟩,hπ,fun _ ↦ rfl⟩
  have he : (B.reorder (π * A.σ)).ν ∘ (B.reorder (π * A.σ)).σ = A.ν ∘ A.σ := by
    ext
    simp [reorder,ν,hπ]
  rw [he]
  exact ha.2.2

theorem Alignment.reorder (h : Alignment A B a d) (σ τ : Perm (Fin n)) :
    Nonempty (Alignment (A.reorder σ) (B.reorder τ) a d) :=
  ⟨⟨h.I,h.u,h.v,h.marks,h.old,h.new⟩⟩

end Order

theorem Chain.align_target (h : Chain D a R d) (hc : B.Presents R) :
    ∃ A B' : Order n, A.Presents D ∧ B'.Presents R ∧ (∃ π, B.Relabel B' π) ∧
      Nonempty (Order.Alignment A B' a d) := by
  obtain ⟨m,A,C,ha,hs,⟨H⟩⟩ := h.alignment
  have e : m = n := (C.card R hs).symm.trans (B.card R hc)
  subst m
  obtain ⟨σ,π,hσ,hπ⟩ := hc.relabel_into hs
  exact ⟨A,C.reorder σ,ha,hσ,⟨_,hπ⟩,H.reorder A.σ σ⟩

theorem Chain.align_source (h : Chain D a R d) (hc : A.Presents D) :
    ∃ A' B : Order n, A'.Presents D ∧ B.Presents R ∧ (∃ π, A.Relabel A' π) ∧
      Nonempty (Order.Alignment A' B a d) := by
  obtain ⟨m,C,B,ha,hs,⟨H⟩⟩ := h.alignment
  have e : m = n := (C.card D ha).symm.trans (A.card D hc)
  subst m
  obtain ⟨σ,π,hσ,hπ⟩ := hc.relabel_into ha
  exact ⟨C.reorder σ,B,hσ,hs,⟨_,hπ⟩,H.reorder σ B.σ⟩

namespace Order

namespace Alignment
variable (S : Alignment A B a d)

def key (i : Fin n) : ℤ := if i ∈ Set.range S.I then -(n:ℤ)-i.val else -i.val
def σ := decreasingOrder S.key
def C := A.reorder S.σ

theorem decreasing_key {i j : Fin n} (h : S.C.earlier i j) : S.key j ≤ S.key i := by
  have he : Antitone (S.key ∘ S.C.σ) := decreasing S.key
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he h.le

theorem earlier_of_key {i j : Fin n} (h : S.key j < S.key i) : S.C.earlier i j := by
  rcases lt_trichotomy (S.C.σ.symm i) (S.C.σ.symm j) with h₁|h₁|h₁
  · exact h₁
  · exact False.elim (h.ne (congrArg _ (S.C.σ.symm.injective h₁.symm)))
  · exact False.elim (h.not_ge (S.decreasing_key h₁))

theorem earlier_first {j : Fin n} (hj : j ∉ Set.range S.I) (i : Fin n) :
    S.C.earlier i j ↔ i < j ∧ i ∉ Set.range S.I := by
  constructor
  · intro h
    have he := S.decreasing_key h
    have hne := S.C.σ.symm.injective.ne_iff.mp (ne_of_lt h)
    rw [key,if_neg hj,key] at he
    split at he
    · omega
    · exact ⟨by omega,by assumption⟩
  · rintro ⟨he,hi⟩
    apply S.earlier_of_key
    rw [key,if_neg hj,key,if_neg hi]
    omega

theorem earlier_passed {i j : Fin n} (hi : i ∉ Set.range S.I) (hj : j ∈ Set.range S.I) :
    S.C.earlier i j := by
  apply S.earlier_of_key
  rw [key,if_pos hj,key,if_neg hi]
  omega

theorem earlier_tail (i j : Fin d) : S.C.earlier (S.I i) (S.I j) ↔ i < j := by
  have h₁ : S.I i ∈ Set.range S.I := ⟨i,rfl⟩
  have h₂ : S.I j ∈ Set.range S.I := ⟨j,rfl⟩
  rw [← S.marks.ordered.lt_iff_lt]
  constructor
  · intro h
    have he := S.decreasing_key h
    have hne := S.C.σ.symm.injective.ne_iff.mp (ne_of_lt h)
    rw [key,if_pos h₂,key,if_pos h₁] at he
    omega
  · intro h
    apply S.earlier_of_key
    rw [key,if_pos h₂,key,if_pos h₁]
    omega

end Alignment

/-! ## The first block in the signed order and its successive parameters -/

namespace Alignment
variable (S : Alignment A B a d)

theorem passed_count (s : Finset (Fin n)) :
    (s.filter fun p ↦ p ∈ Set.range S.I).card =
    (univ.filter fun i ↦ S.I i ∈ s).card := by
  rw [← card_image_of_injective _ S.marks.ordered.injective]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hm,j,rfl⟩
    exact ⟨j,hm,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨hj,j,rfl⟩

theorem selected_count : (univ.filter fun i ↦ i ∉ Set.range S.I).card = n-d := by
  have h := card_filter_add_card_filter_not (s := univ) (fun p ↦ p ∈ Set.range S.I)
  rw [S.passed_count] at h
  simp only [mem_univ,filter_true,card_univ,Fintype.card_fin] at h
  omega

theorem initial (i : Fin n) : S.C.initialLabel (n-d) i ↔ i ∉ Set.range S.I := by
  rw [initialLabel,← card_before,← S.selected_count]
  constructor
  · intro h hi
    refine h.not_ge (card_le_card fun j hj ↦ ?_)
    exact mem_filter.mpr ⟨mem_univ _,S.earlier_passed (mem_filter.mp hj).2 hi⟩
  · intro hi
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,((S.earlier_first hi _).mp (mem_filter.mp hj).2).2⟩
    · exact fun h ↦ (lt_irrefl _) (mem_filter.mp h).2

theorem position {i : Fin n} (hi : i ∉ Set.range S.I) :
    (S.C.σ.symm i).val + passedBefore S.I i = i.val := by
  have h := card_filter_add_card_filter_not (s := Iio i) (fun p ↦ p ∈ Set.range S.I)
  have he : ((Iio i).filter fun p ↦ p ∉ Set.range S.I) = univ.filter fun p ↦ S.C.earlier p i := by
    ext p
    simp only [mem_filter,mem_Iio,S.earlier_first hi,mem_univ,true_and]
  rw [he,card_before,S.passed_count,Fin.card_Iio] at h
  simp only [mem_Iio] at h
  exact (add_comm _ _).trans h

theorem successive : S.C.successive (n-d) S.u a := by
  intro i hi
  have he := (S.initial i).mp hi
  rw [S.marks.take i he,testAt]
  have hh := S.position he
  omega

theorem ordered (ha : A.Presents D) : S.C.orderedBlock (n-d) := by
  intro i j hj h
  exact ha.2.1 (((S.earlier_first ((S.initial j).mp hj) i).mp h).1.le)

theorem new_successive : (B.reorder S.σ).successive (n-d) (increased S.I S.u) (a+1) := by
  intro i hi
  have hh := (S.initial i).mp hi
  rw [increased,boxes_of_injective S.marks.ordered.injective,if_neg hh,S.successive i hi]
  change a + ((S.C.σ.symm i).val : ℤ) + 1 - 0 = a + 1 + (S.C.σ.symm i).val
  omega

theorem new_ordered (hb : B.Presents R) : (B.reorder S.σ).orderedBlock (n-d) := by
  intro i j hj h
  exact hb.2.1 (((S.earlier_first ((S.initial j).mp hj) i).mp h).1.le)

end Alignment

/-- The two normalized maps may have singular image. -/
structure Shift (A B : Order n) (a : ℤ) (d : ℕ) extends Alignment A B a d where
  X : A.SignedMap toAlignment.σ u v
  Y : B.SignedMap toAlignment.σ (increased I u) v

theorem Alignment.shift (h : Alignment A B a d) (ha : A.Presents D) (hb : B.Presents R) :
    Nonempty (Shift A B a d) := by
  obtain ⟨X⟩ := signed_map ha h.old h.σ
  obtain ⟨Y⟩ := signed_map hb h.new h.σ
  exact ⟨⟨h,X,Y⟩⟩

end Order

end Upq.Angular

end
