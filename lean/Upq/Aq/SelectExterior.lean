import Upq.Aq.LeviTensor

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open scoped Classical
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J : Columns} {c d : Column} {k δ : ℤ} {α β γ : Type}

theorem single_iso {U V : SimpleObject G} (h : singletonClass G U = singletonClass G V) :
    Nonempty (U.val ≅ V.val) := by
  have he : (Quot.mk _ U : Class G) = Quot.mk _ V :=
    Finsupp.single_left_injective (one_ne_zero : (1:ℤ) ≠ 0) h
  exact Quotient.exact (s := Setoid.comap Subtype.val
    (CategoryTheory.isIsomorphicSetoid (Representations.{0} G.pair))) (a := U) (b := V) he

theorem zero_iso (hx : Subsingleton X.V) (hy : Subsingleton Y.V) : Nonempty (X ≅ Y) :=
  ⟨((zero_iff X).mpr hx).iso ((zero_iff Y).mpr hy)⟩

namespace Family
variable (M : Family G)

theorem value {X : Representations.{0} G.pair} (hs : Signature I p q) (ha : Admissible I)
    (hx : Induces G I X) :
    Subsingleton X.V ∧ initial M.V I = 0 ∨
      ∃ (hc : X.IsHarishChandra) (hi : X.IsIrreducible), initial M.V I = singletonClass G ⟨X,hc,hi⟩ := by
  rcases subsingleton_or_nontrivial X.V with h|h
  · exact .inl ⟨h,M.zero hs ha hx h⟩
  have hc := (External.mediocre hs ha hx h).1
  have hi := (External.mediocre hs ha hx h).2
  exact .inr ⟨hc,hi,M.simple hs ha hx hc hi⟩

theorem iso (hs : Signature I p q) (hs' : Signature J p q) (ha : Admissible I) (ha' : Admissible J)
    (hx : Induces G I X) (hy : Induces G J Y) (he : initial M.V I = initial M.V J) :
    Nonempty (X ≅ Y) := by
  rcases M.value hs ha hx with ⟨x,h⟩|⟨a,b,h⟩ <;>
    rcases M.value hs' ha' hy with ⟨y,g⟩|⟨u,v,g⟩ <;> rw [h,g] at he
  · exact zero_iso x y
  · exact False.elim (Finsupp.single_ne_zero.mpr one_ne_zero he.symm)
  · exact False.elim (Finsupp.single_ne_zero.mpr one_ne_zero he)
  exact single_iso he

end Family

/-! ## Selection in the presence of a full string

Suppose that, after movement, all the entries still lie in a single
string among the original factors. If its new entries are distinct,
they exhaust that string. Their sum is unchanged, so none of them moved.
If the degree equals the number of remaining entries, they all moved. -/

namespace ExteriorStep
variable [Fintype α] [Fintype β]

def lastPart : α ⊕ β → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

theorem size : (∑ i : α ⊕ β, (lastPart i).toNat) = Fintype.card β := by
  simp [Fintype.sum_sum_type,lastPart]

theorem fixed {x : α → ℤ} {b : α → Bool}
    (hd : δ ≠ 0) (he : enum (fun i ↦ x i + δ * (b i).toNat) = enum x) :
    ∀ i, b i = false := by
  have he' : ∑ i, (x i + δ * (b i).toNat) = ∑ i, x i :=
    congrArg Multiset.sum he
  rw [sum_add_distrib,← mul_sum,add_eq_left,mul_eq_zero] at he'
  have h : ∑ i, (b i).toNat = 0 := by exact_mod_cast he'.resolve_left hd
  intro i
  have hi := sum_eq_zero_iff.mp h i (mem_univ _)
  cases e : b i <;> simp [e] at hi ⊢

theorem all_last {s : α ⊕ β → Bool}
    (hf : ∀ i, s (.inl i) = false) (hm : ∑ i, (s i).toNat = Fintype.card β) : s = lastPart := by
  rw [Fintype.sum_sum_type] at hm
  have he : (∑ i, (s (.inr i)).toNat) = ∑ _ : β, (1:ℕ) := by simpa [hf] using hm
  have hl (i : β) (_ : i ∈ univ) : (s (.inr i)).toNat ≤ 1 := by cases s (.inr i) <;> decide
  funext i
  rcases i with i | i
  · exact hf i
  have hi := (sum_eq_sum_iff_of_le hl).mp he i (mem_univ _)
  cases e : s (.inr i) <;> simp [e,lastPart] at hi ⊢

theorem unique {v : α ⊕ β → Cell} {s : α ⊕ β → Bool}
    (hd : δ ≠ 0) (hk : ∀ i, (v (.inl i)).1 = k)
    (hr : (enum (move δ v s)).Nodup)
    (hs : ∀ i, ∃ j, (v (.inl j)).2 = (move δ v s i).2)
    (hm : ∑ i, (s i).toNat = Fintype.card β) :
    s = lastPart := by
  let x := fun i ↦ (v (.inl i)).2
  let y := fun i ↦ (move δ v s (.inl i)).2
  have hy : (enum y).Nodup := by
    rw [enum_sum,Multiset.nodup_add] at hr
    apply Multiset.Nodup.of_map (Prod.mk k)
    rw [enum_map]
    have he : Prod.mk k ∘ y = move δ v s ∘ Sum.inl := by
      funext i
      exact Prod.ext (hk i).symm rfl
    rw [he]
    exact hr.1
  have he : enum y = enum x := by
    apply Multiset.eq_of_le_of_card_le _ (by simp)
    apply (Multiset.le_iff_subset hy).mpr
    intro z hz
    obtain ⟨i,rfl⟩ := mem_enum.mp hz
    exact mem_enum.mpr (hs (.inl i))
  exact all_last (fixed (x := x) (b := s ∘ Sum.inl) hd he) hm

theorem project (M : Family G) (hI : Signature I p q) (hδ : δ = 1 ∨ δ = -1)
    (v : α ⊕ β → Cell) (hv : enum v = cells 0 I)
    (hk : ∀ i, (v (.inl i)).1 = k)
    (hu : opens 0 J = opens 0 I) (hl : closes 0 J = closes 0 I)
    (he : enum (move δ v lastPart) = cells 0 J)
    (ht : ∀ z ∈ entries J, ∃ j, (v (.inl j)).2 = z) :
    M.project δ (Fintype.card β) (entries J) (initial M.V I) = initial M.V J := by
  have hc := M.tensor hI v (hv.symm ▸ cells_nodup 0 I) (by rw [hv,cells_fst])
    δ hδ (Fintype.card β) (entries J)
  rw [hv] at hc
  rw [initial,hc,sum_eq_single_of_mem lastPart (mem_univ _)]
  · rw [if_pos ⟨size,by rw [he,cells_snd]⟩,he,initial,hu,hl]
  intro s _ hs
  split
  next h =>
    refine M.singular _ _ _ fun hr ↦ hs (unique (by omega) hk hr ?_ h.1)
    intro i
    apply ht
    rw [← h.2,enum_map]
    exact mem_enum.mpr ⟨i,rfl⟩
  rfl

end ExteriorStep

end Upq.Aq.Pf

end
