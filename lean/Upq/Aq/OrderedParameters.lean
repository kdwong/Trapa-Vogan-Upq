import Upq.Aq.ParameterRecovery
import Upq.Aq.OrderedDatum

/-! # Independent reversals of the ordered parallelograms -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
open Pf
variable {p q m n : ℕ} {D E : Blocks} {d : UnitaryBlockDatum p q}

variable {e : UnitaryBlockDatum p q} {b c : UnitaryBlock}

/-- The reversals allowed by Langlands uniqueness in block coordinates. -/
def Equivalent (d e : UnitaryBlockDatum p q) : Prop :=
  ∃ s : Fin d.length → Bool, (∀ k, s k = true →
    (d.block k).IsParallelogram ∧ ∀ j, 0 < (d.block k).exponent j) ∧ d.orient s = e

theorem SameParameter.content (h : SameParameter b c) :
    b.twiceContent = c.twiceContent := by
  rcases h with rfl|⟨_,_,rfl⟩ <;> rfl

theorem SameParameter.reverse (h : SameParameter b c) :
    ∃ s : Bool, (s = true → b.IsParallelogram ∧ ∀ j, 0 < b.exponent j) ∧
      {b with shape := if s then b.reversed.shape else b.shape} = c := by
  rcases h with rfl|⟨hp,he,rfl⟩
  · exact ⟨false,by simp,rfl⟩
  exact ⟨true,fun _ ↦ ⟨hp,he⟩,rfl⟩

private theorem row_unique {f g : Fin m → Fin n} (hf : Antitone f) (hg : Antitone g)
    (he : ∀ i, (univ.filter fun j ↦ f j = i).card = (univ.filter fun j ↦ g j = i).card) :
    f = g := by
  have h : enum f = enum g := Multiset.ext.mpr (fun i ↦ by
    rw [enum_count,enum_count,Fintype.card_subtype,Fintype.card_subtype,he])
  rw [enum_ofFn,enum_ofFn,Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (h.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hf h.le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hg h.le))

theorem Equivalent.related (h : Equivalent d e) :
    Multiset.Rel SameParameter (unordered d) (unordered e) := by
  obtain ⟨s,hs,rfl⟩ := h
  rw [unordered,unordered,← Fin.univ_val_map,← Fin.univ_val_map,Multiset.rel_map]
  apply (Multiset.rel_eq.mpr (rfl : (univ : Finset (Fin d.length)).val = univ.val)).mono
  intro i _ j _ hij
  subst j
  cases h : s i
  · left
    simp [UnitaryBlockDatum.orient,h]
  obtain ⟨hp,he⟩ := hs i h
  right
  refine ⟨hp,he,?_⟩
  simp only [UnitaryBlockDatum.orient,h,if_true]
  rfl

theorem equivalent_of_rel (hd : d.IsValid) (he : e.IsValid)
    (h : Multiset.Rel SameParameter (unordered d) (unordered e)) :
    Equivalent d e := by
  have hl : d.length = e.length := by
    simpa [unordered] using Multiset.card_eq_card_of_rel h
  obtain ⟨m,x,u,v⟩ := d
  obtain ⟨n,y,a,b⟩ := e
  change m = n at hl
  subst n
  have H : (List.ofFn (UnitaryBlock.twiceContent ∘ x)).Perm
      (List.ofFn (UnitaryBlock.twiceContent ∘ y)) := by
    have hc : (List.ofFn x : Blocks).map UnitaryBlock.twiceContent =
        (List.ofFn y : Blocks).map UnitaryBlock.twiceContent := by
      rw [← Multiset.rel_eq,Multiset.rel_map]
      exact h.mono (fun _ _ _ _ e ↦ e.content)
    rwa [Multiset.map_coe,Multiset.map_coe,List.map_ofFn,List.map_ofFn,
      Multiset.coe_eq_coe] at hc
  have eq : (UnitaryBlock.twiceContent ∘ x) = (UnitaryBlock.twiceContent ∘ y) :=
    List.ofFn_injective (H.eq_of_pairwise' (r := (· ≤ ·))
      (List.pairwise_ofFn.mpr fun _ _ h ↦ (content_strict hd h).le)
      (List.pairwise_ofFn.mpr fun _ _ h ↦ (content_strict he h).le))
  have hr (i) : SameParameter (x i) (y i) := by
    obtain ⟨c,hc,hp⟩ := Multiset.exists_mem_of_rel_of_mem h (block_mem _ i)
    obtain ⟨j,rfl⟩ := block_index hc
    have hij : i = j := (content_strict he).injective ((congrFun eq i).symm.trans hp.content)
    subst j
    exact hp
  choose s hs hb using fun i ↦ (hr i).reverse
  have ht : u = a := row_unique hd.2.2.2.2.1 he.2.2.2.2.1 fun i ↦
    (hd.2.2.1 i).trans ((congrArg UnitaryBlock.topSize (hb i)).trans (he.2.2.1 i).symm)
  have hl : v = b := row_unique hd.2.2.2.2.2.1 he.2.2.2.2.2.1 fun i ↦
    (hd.2.2.2.1 i).trans ((congrArg UnitaryBlock.bottomSize (hb i)).trans (he.2.2.2.1 i).symm)
  subst a b
  exact ⟨s,hs,congrArg (fun z ↦ UnitaryBlockDatum.mk m z u v) (funext hb)⟩

theorem ordered_parameter_iff (hd : d.IsValid) (he : e.IsValid) :
    Equivalent d e ↔ (unordered d).positive = (unordered e).positive ∧
      (unordered d).tempered = (unordered e).tempered :=
  (show Equivalent d e ↔ Multiset.Rel SameParameter (unordered d) (unordered e) from
    ⟨Equivalent.related,equivalent_of_rel hd he⟩).trans (parameter_iff (valid hd) (valid he))

end Upq.Aq.Blocks
end
