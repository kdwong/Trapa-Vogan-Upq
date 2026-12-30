import Upq.Aq.Saturation
import Upq.Aq.Restoration
import Upq.EndpointProducts

/-! # The paired and unpaired contributions to a large-rank character -/

noncomputable section
open ClassicalFPP Multiset
namespace Upq.Aq

def translateEntries (d : ℤ) (L : Multiset ℤ) : Multiset ℤ := L.map (fun k ↦ k+d)

theorem translateEntries_inj (d : ℤ) : Function.Injective (translateEntries d) :=
  Multiset.map_injective (fun _ _ h ↦ add_right_cancel h)

@[simp] theorem translateEntries_add (d : ℤ) (L R : Multiset ℤ) :
    translateEntries d (L+R) = translateEntries d L + translateEntries d R :=
  Multiset.map_add _ _ _

namespace Blocks
open Angular
variable {D : Blocks} {p q h : ℕ} {L : Multiset ℤ} {r d : ℤ}

def upValue (c : Character) := (c.1:ℝ)/2 + c.2
def downValue (c : Character) := (c.1:ℝ)/2 - c.2
def half (x : ℤ) := (x:ℝ)/2

theorem signed (hv : ∀ b ∈ D, b.IsValid) :
    D.bind (fun b ↦ (b.signedCoordinateList : Multiset ℝ)) =
      D.paired.map upValue + D.paired.map downValue +
        (D.singles.map half + D.negatives.map half) := by
  induction D using Multiset.induction_on with
  | empty => simp [paired,singles,negatives]
  | @cons b D ih =>
    have hb := size_diff (hv b (mem_cons_self _ _))
    have he := ih (fun c h ↦ hv c (mem_cons_of_mem h))
    rw [cons_bind,he]
    have hr : b.topSize + b.bottomSize - 2 * min b.topSize b.bottomSize =
        (if b.bottomSize < b.topSize then 1 else 0) +
        (if b.topSize < b.bottomSize then 1 else 0) := by split_ifs <;> omega
    simp only [paired,singles,negatives,cons_bind,filter_cons,map_add,map_map,
      UnitaryBlock.signedCoordinateList,hr,← coe_add,coe_replicate,replicate_add,Function.comp_def,
      upValue,downValue,half,UnitaryBlock.content,← Fin.univ_val_map]
    split_ifs <;> simp only [map_singleton,map_zero,replicate_one,replicate_zero,add_zero,zero_add] <;> ac_rfl

theorem steps_scaled (hp : p = q+h) :
    (steps h).map half = (string (q:ℤ) h).map (physical (p+q)) := by
  apply Multiset.eq_of_le_of_card_le
  · have hn := (Finset.univ : Finset (Fin h)).nodup
    have hh : Function.Injective half := by
      intro a b hh
      unfold half at hh
      exact Int.cast_injective (by linarith : (a:ℝ) = b)
    apply (le_iff_subset ((hn.map (staircase_strict h).injective).map hh)).mpr
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp ht
    refine mem_map.mpr ⟨(q:ℤ) + h - 1 - i.val,mem_string.mpr (by omega),?_⟩
    rw [physical,half,staircase,hp]
    push_cast
    ring
  · simp [steps]

theorem paired_mem {c : Character} (hc : c ∈ D.paired) :
    ∃ b ∈ D, ∃ i, c = (b.twiceContent,b.exponent i) := by
  obtain ⟨b,hb,he⟩ := mem_bind.mp hc
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  exact ⟨b,hb,i,rfl⟩

theorem contains_pair (hv : D.Valid p q) (hd : D.Coordinates (p+q) L)
    (hshift : r + 2*d = 1 - (p+q:ℕ)) {c : Character} (hc : c ∈ D.paired) :
    ∃ x : Angular.Row, x.character r = c := by
  obtain ⟨b,hb,i,rfl⟩ := paired_mem hc
  obtain ⟨u,_,hu⟩ := hd.mem hb ((b.mem_signedCoordinateList_iff _).mpr (.inl ⟨i,.inl rfl⟩))
  obtain ⟨v,_,hv'⟩ := hd.mem hb ((b.mem_signedCoordinateList_iff _).mpr (.inl ⟨i,.inr rfl⟩))
  have hn := (hv.2.2.2 b hb).1.2.2.2 i
  have hu' : v ≤ u := Int.cast_le (R := ℝ) |>.mp (by linarith)
  unfold UnitaryBlock.content at hu hv'
  have he : (u:ℝ) + v + (1 - (↑(p+q:ℕ) : ℝ)) = b.twiceContent := by linarith
  have hi : u + v + (1 - (p+q:ℕ)) = b.twiceContent := by exact_mod_cast he
  refine ⟨⟨u+d,v+d,by omega⟩,Prod.ext ?_ ?_⟩
  · change u+d+(v+d)+r = b.twiceContent
    omega
  · change ((↑(u+d-(v+d)) : ℝ)/2) = b.exponent i
    rw [add_sub_add_right_eq_sub,Int.cast_sub]
    linarith

theorem parameters (hv : D.Valid p q) (hd : D.Coordinates (p+q) L)
    (hshift : r + 2*d = 1 - (p+q:ℕ)) : ∃ T, ClassOf r T = D.paired := by
  suffices ∀ S : Multiset Character, S ⊆ D.paired → ∃ T, ClassOf r T = S from
    this _ (Subset.refl _)
  intro S
  induction S using Multiset.induction_on with
  | empty => exact fun _ ↦ ⟨0,by simp [ClassOf]⟩
  | @cons c S ih =>
    intro hs
    obtain ⟨x,rfl⟩ := contains_pair hv hd hshift (hs (mem_cons_self _ _))
    obtain ⟨T,hT⟩ := ih (fun _ h ↦ hs (mem_cons_of_mem h))
    exact ⟨x ::ₘ T,by rw [← hT]; exact map_cons _ _ _⟩

end Blocks
end Upq.Aq
