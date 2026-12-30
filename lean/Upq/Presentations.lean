import Upq.OppositionWord
import Upq.UpperTrapezoids

/-! # Existence of both orders and uniqueness of the ordered angular character -/

noncomputable section
namespace Upq.Angular
open Multiset
variable {n : ℕ}

theorem Order.present (f : Fin n → Row) (ha : Antitone (Row.γ ∘ f)) :
    ∃ A : Order n, A.row = f ∧ A.Presents (Finset.univ.val.map f) :=
  ⟨⟨f,decreasingOrder (Row.radius ∘ f)⟩,rfl,rfl,ha,decreasing _⟩

theorem presentation (D : Rows) : ∃ A : Order D.card, A.Presents D := by
  induction D using Multiset.induction_on with
  | empty =>
    refine ⟨⟨Fin.elim0,Equiv.refl _⟩,?_,?_,?_⟩
    · apply Multiset.card_eq_zero.mp
      rw [Order.rows,card_map,← Finset.card,Finset.card_univ,Fintype.card_fin,card_zero]
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | cons x D ih =>
    obtain ⟨A,hA⟩ := ih
    rw [card_cons]
    let f := Fin.snoc (α := fun _ : Fin (D.card+1) ↦ Row) A.row x
    let e := decreasingOrder (Row.γ ∘ f)
    obtain ⟨B,_,hb⟩ := Order.present (f ∘ e) (decreasing (Row.γ ∘ f))
    have he : Finset.univ.val.map e = Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_of_surjective (f := e.toEmbedding) e.surjective)
    have hh : Finset.univ.val.map f = x ::ₘ D := by
      rw [Fin.univ_castSuccEmb D.card,Finset.cons_val,Finset.map_val,
          map_cons,map_map]
      rw [show f (Fin.last _) = x by simp [f]]
      apply congrArg (Multiset.cons x)
      apply Eq.trans _ hA.1
      exact map_congr rfl fun i _ ↦ by change f i.castSucc = _; simp [f]
    rw [← map_map,he,hh] at hb
    exact ⟨B,hb⟩

theorem sorted_le {f g : Weight n} (hf : Antitone f) (hg : Antitone g)
    (he : Finset.univ.val.map f = Finset.univ.val.map g) (i) : f i ≤ g i := by
  by_contra! h
  let P := fun b : ℤ ↦ g i < b
  have hh := congrArg (fun s ↦ (Multiset.filter P s).card) he
  simp only [filter_map,card_map] at hh
  have hs : Finset.univ.filter (P ∘ g) ⊆ Finset.univ.filter (P ∘ f) := by
    intro j hj
    have hj' : g i < g j := (Finset.mem_filter.mp hj).2
    have hl : j < i := lt_of_not_ge fun hle ↦ hj'.not_ge (hg hle)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,h.trans_le (hf hl.le)⟩
  have hs' := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩,by simp [P]⟩)
  exact hs'.ne (by simpa only [Finset.card,Finset.filter_val] using hh.symm)

theorem Order.same_γ {A B : Order n} {D : Rows} (ha : A.Presents D) (hb : B.Presents D) :
    A.γ = B.γ := by
  have h : Finset.univ.val.map A.γ = Finset.univ.val.map B.γ := by
    simpa only [rows,map_map] using! congrArg (Multiset.map Row.γ) (ha.1.trans hb.1.symm)
  exact funext fun i ↦ le_antisymm (sorted_le ha.2.1 hb.2.1 h i) (sorted_le hb.2.1 ha.2.1 h.symm i)

end Upq.Angular
