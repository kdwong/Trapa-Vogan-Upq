import Upq.Aq.CharacterCriterion

/-! # Ordered compact slots and the action of the Levi Weyl group -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}
variable {v u : Table q} {F : Rows → ℂ} {π ρ : Perm (Fin q)} {σ : Perm (Pos q)}

def color (s : Table q) (i : Pos q) := (s i).1
def up (s : Table q) (i : Fin q) := (upperAt s i).1
def down (s : Table q) (i : Fin q) := (lowerAt s i).1

structure Ordered (I : Columns) (s : Table q) : Prop where
  array : Layout I s
  heads : left s = opens 0 I
  ascend : Monotone (up s)
  descend : Monotone (down s)

theorem Ordered.feet (h : Ordered I s) : right s = closes 0 I := by
  have he := colors s
  rw [h.array,cells_fst,h.heads] at he
  exact add_left_cancel he

theorem sorted_enum (L : Multiset ℤ) (h : L.card = q) :
    ∃ f : Fin q → ℤ, Monotone f ∧ enum f = L := by
  obtain ⟨x,rfl⟩ := enumerate (α := Fin q) L (h.trans (Fintype.card_fin q).symm)
  exact ⟨x ∘ Tuple.sort x,Tuple.monotone_sort x,enum_comp _ _⟩

theorem ordered (hi : Signature I q q) : ∃ s : Table q, Ordered I s := by
  obtain ⟨s,hs⟩ := layout hi
  obtain ⟨u,hu,he⟩ := sorted_enum (opens 0 I) ((opens_card ..).trans hi.1)
  obtain ⟨v,hv,hf⟩ := sorted_enum (closes 0 I) ((closes_card ..).trans hi.2)
  have ha : enum (Prod.fst ∘ s) = enum (Sum.elim u v) := by
    rw [← enum_map,hs,cells_fst,enum_sum (Sum.elim u v),← he,← hf]
    rfl
  obtain ⟨τ,hτ⟩ := enum_equiv ha
  have hl : up (s ∘ τ) = u := funext fun i ↦ (congrFun hτ (.inl i)).symm
  have hr : down (s ∘ τ) = v := funext fun i ↦ (congrFun hτ (.inr i)).symm
  exact ⟨_,hs.permute τ,(congrArg enum hl).trans he,hl.symm ▸ hu,hr.symm ▸ hv⟩

def SameColors (s v : Table q) := color s = color v

theorem color_comp (s : Table q) (σ : Perm (Pos q)) : color (s ∘ σ) = color s ∘ σ := rfl

theorem same_colors_iff : SameColors s v ↔ up s = up v ∧ down s = down v := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i),funext fun i ↦ congrFun h (.inr i)⟩,?_⟩
  rintro ⟨hl,hr⟩
  exact funext (by rintro (i|i); exact congrFun hl i; exact congrFun hr i)

theorem SameColors.comp (h : SameColors s v) (σ : Perm (Pos q)) :
    SameColors (s ∘ σ) (v ∘ σ) := congrArg (· ∘ ⇑σ) (show color s = color v from h)

theorem same_colors_comp (σ : Perm (Pos q)) :
    SameColors (s ∘ σ) (v ∘ σ) ↔ SameColors s v :=
  ⟨fun h ↦ funext fun j ↦ by
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact congrFun h i,fun h ↦ h.comp _⟩

def both (π ρ : Perm (Fin q)) : Perm (Pos q) := π.sumCongr ρ
def assign (π : Perm (Fin q)) := both 1 π

theorem ε_assign (π : Perm (Fin q)) : ε (assign π) = ε π := by simp [assign,both]

theorem same_both : SameColors (s ∘ both π ρ) v ↔
    up s ∘ π = up v ∧ down s ∘ ρ = down v := same_colors_iff

def Weak (s : Table q) := ∀ i, up s i ≤ down s i

theorem weak_or_tie (h : Weak s) : Rising s ∨ ∃ i, up s i = down s i := by
  by_cases hh : ∃ i, up s i = down s i
  · exact .inr hh
  exact .inl fun i ↦ lt_of_le_of_ne (h i) (fun e ↦ hh ⟨i,e⟩)

/-! ## Cancellation at a pair of slots in the same column -/

def fibre (s v : Table q) (F : Rows → ℂ) :=
  ∑ σ : Perm (Pos q), if SameColors (s ∘ σ) v then ε σ * F (labels (s ∘ σ)) else 0

theorem fibre_comp (s v : Table q) (F : Rows → ℂ) (ρ : Perm (Pos q)) :
    fibre s (v ∘ ρ) F = ∑ σ : Perm (Pos q),
      if SameColors (s ∘ σ) v then ε (σ*ρ) * F (labels ((s ∘ σ) ∘ ρ)) else 0 := by
  rw [fibre,← Equiv.sum_comp (Equiv.mulRight ρ)]
  apply sum_congr rfl
  intro σ _
  change (if SameColors ((s ∘ σ) ∘ ρ) (v ∘ ρ) then ε (σ*ρ) * F _ else 0) = _
  rw [same_colors_comp]
  rfl

theorem simultaneous_fibre (s v : Table q) (F : Rows → ℂ) (π : Perm (Fin q)) :
    fibre s (v ∘ simultaneously π) F = fibre s v F := by
  rw [fibre_comp,fibre]
  simp only [ε_mul,simultaneously_ε,mul_one,simultaneously_labels]

theorem tie_labels (s : Table q) (i : Fin q) :
    labels (s ∘ swap (Sum.inl i) (Sum.inr i)) = labels s := by
  apply congrArg enum
  funext j
  by_cases hij : j = i
  · subst j; simp [edge,upperAt,lowerAt]; exact pair_symm _ _
  rw [edge,edge,upperAt,lowerAt,upperAt,lowerAt,Function.comp_apply,Function.comp_apply,
    swap_apply_of_ne_of_ne (by simpa) (by simp),swap_apply_of_ne_of_ne (by simp) (by simpa)]

theorem tie_colors {i : Fin q} (h : up v i = down v i) :
    SameColors (v ∘ swap (Sum.inl i) (Sum.inr i)) v := by
  let L : Pos q := .inl i
  let R : Pos q := .inr i
  change color v ∘ (swap L R).toFun = color v
  funext j
  by_cases h₁ : j = L
  · subst j; exact (congrArg (color v) (swap_apply_left L R)).trans h.symm
  by_cases h₂ : j = R
  · subst j; exact (congrArg (color v) (swap_apply_right L R)).trans h
  exact congrArg (color v) (swap_apply_of_ne_of_ne h₁ h₂)

theorem tie_cancel (s v : Table q) (F : Rows → ℂ) (i : Fin q) (h : up v i = down v i) :
    fibre s v F = 0 := by
  let τ : Perm (Pos q) := swap (.inl i) (.inr i)
  have he : fibre s (v ∘ τ) F = fibre s v F := by
    simp only [fibre,SameColors,show color (v ∘ τ) = color v from tie_colors h]
    apply sum_congr rfl; intros; split <;> rename_i he <;> simp only [he,if_false,if_true]
  rw [fibre_comp,fibre] at he
  have hε : ε τ = -1 := ε_swap (by simp)
  have hn (P : Prop) [Decidable P] (z : ℂ) : (if P then -z else 0) = -(if P then z else 0) := by split <;> simp
  simp only [ε_mul,hε,show ∀ u : Table q, labels (u ∘ τ) = labels u from fun u ↦ tie_labels u i,
    mul_neg,mul_one,neg_mul,hn,sum_neg_distrib] at he
  exact neg_eq_self.mp he

def signed (s v : Table q) (F : Rows → ℂ) := if Rising v then fibre s v F else 0

theorem weak_fibre (s v : Table q) (F : Rows → ℂ) :
    (if Weak v then fibre s v F else 0) = signed s v F := by
  rw [signed]
  by_cases hr : Rising v
  · have hw : Weak v := fun i ↦ (hr i).le
    rw [if_pos hw,if_pos hr]
  rw [if_neg hr]
  split
  · rename_i hw
    obtain ⟨i,hi⟩ := (weak_or_tie hw).resolve_left hr
    exact tie_cancel _ _ _ _ hi
  rfl

/-! ## From the expansion by bijections to sums with prescribed colors -/

def pairingSum (s : Table q) (F : Rows → ℂ) : ℂ :=
  ∑ π : Perm (Fin q), if Weak (s ∘ assign π) then ε π * F (labels (s ∘ assign π)) else 0

def alternant (s : Table q) (F : Rows → ℂ) : ℂ :=
  ∑ σ : Perm (Pos q), if SameColors (s ∘ σ) s then ε σ * pairingSum (s ∘ σ) F else 0

theorem SameColors.weak (h : SameColors s v) : Weak s ↔ Weak v := by
  have he := same_colors_iff.mp h
  simp only [Weak,he.1,he.2]

theorem SameColors.rising (h : SameColors s v) : Rising s ↔ Rising v := by
  have he := same_colors_iff.mp h
  change (∀ i, up s i < down s i) ↔ (∀ i, up v i < down v i)
  rw [he.1,he.2]

theorem by_slots (s : Table q) (F : Rows → ℂ) :
    alternant s F = ∑ π : Perm (Fin q), signed s (s ∘ assign π) F := by
  unfold alternant pairingSum
  have hsum (P : Prop) [Decidable P] (f : Perm (Fin q) → ℂ) :
      (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by split <;> simp_all
  simp only [mul_sum,hsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  rw [← weak_fibre,fibre_comp]
  by_cases hw : Weak (s ∘ assign π)
  · rw [if_pos hw]
    apply sum_congr rfl
    intro σ _
    by_cases he : SameColors (s ∘ σ) s
    · rw [if_pos he,if_pos he,if_pos ((he.comp _).weak.mpr hw),ε_mul,ε_assign,mul_assoc]
    rw [if_neg he,if_neg he]
  rw [if_neg hw]
  apply sum_eq_zero
  intro σ _
  by_cases he : SameColors (s ∘ σ) s
  · rw [if_pos he,if_neg (mt (he.comp _).weak.mp hw),mul_zero]
  rw [if_neg he]

theorem signed_simultaneous (s v : Table q) (F : Rows → ℂ) (π : Perm (Fin q)) :
    signed s (v ∘ simultaneously π) F = signed s v F := by
  have he : Rising (v ∘ simultaneously π) ↔ Rising v := by
    refine ⟨?_,fun h i ↦ h (π i)⟩
    intro h j
    obtain ⟨i,rfl⟩ := π.surjective j
    exact h i
  rw [signed,signed,he,simultaneous_fibre]

theorem permute_edges (s : Table q) (F : Rows → ℂ) (ρ : Perm (Fin q)) :
    ∑ π : Perm (Fin q), signed s (s ∘ both ρ π) F = alternant s F := by
  rw [by_slots,← Equiv.sum_comp (Equiv.mulRight ρ)]
  apply sum_congr rfl
  intro π _
  rw [← signed_simultaneous s (s ∘ assign π) F ρ]
  have he : s ∘ both ρ ((Equiv.mulRight ρ) π) = (s ∘ assign π) ∘ simultaneously ρ := by
    funext i; cases i <;> rfl
  rw [he]

theorem double_alternant (s : Table q) (F : Rows → ℂ) :
    ∑ ρ : Perm (Fin q), ∑ π : Perm (Fin q), signed s (s ∘ both ρ π) F =
      Fintype.card (Perm (Fin q)) * alternant s F := by
  simp only [permute_edges,sum_const,card_univ,nsmul_eq_mul]

/-! ## Numberings of the two ends of the edges -/

def copies (s v : Table q) : ℂ :=
  ∑ ρ : Perm (Fin q), ∑ π : Perm (Fin q),
    if SameColors v (s ∘ both ρ π) then 1 else 0

theorem copies_pos (s : Table q) : copies s s ≠ 0 := by
  let H := fun ρ π : Perm (Fin q) ↦ SameColors s (s ∘ both ρ π)
  let n := fun ρ ↦ (univ.filter (H ρ)).card
  have he : copies s s = (↑(∑ ρ, n ρ) : ℂ) := by
    rw [copies,Nat.cast_sum]
    apply sum_congr rfl
    intro ρ _
    exact sum_boole (H ρ) _
  have hm : 0 < n 1 := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,
    funext (by rintro (i|i) <;> rfl)⟩⟩
  have hn := hm.trans_le (single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (mem_univ 1))
  rw [he]
  exact_mod_cast hn.ne'

theorem copies_eq (hl : left v = left s) (hr : right v = right s) :
    copies s v = copies s s := by
  obtain ⟨κ,hκ⟩ := enum_equiv (show enum (up s) = enum (up v) from hl.symm)
  obtain ⟨ι,hι⟩ := enum_equiv (show enum (down s) = enum (down v) from hr.symm)
  unfold copies
  rw [← Equiv.sum_comp (Equiv.mulRight κ)]
  apply sum_congr rfl
  intro ρ _
  rw [← Equiv.sum_comp (Equiv.mulRight ι)]
  apply sum_congr rfl
  intro π _
  have he : SameColors v (s ∘ both ((Equiv.mulRight κ) ρ) ((Equiv.mulRight ι) π)) ↔
      SameColors s (s ∘ both ρ π) := by
    rw [same_colors_iff,same_colors_iff,hκ,hι]
    change (up s ∘ κ = (up s ∘ ρ) ∘ κ ∧ down s ∘ ι = (down s ∘ π) ∘ ι) ↔ _
    rw [Function.Surjective.injective_comp_right κ.surjective |>.eq_iff,
        Function.Surjective.injective_comp_right ι.surjective |>.eq_iff]
    rfl
  rw [he]

theorem copies_zero (h : left v ≠ left s) : copies s v = 0 := by
  unfold copies
  apply sum_eq_zero
  intro ρ _
  apply sum_eq_zero
  intro π _
  apply if_neg
  intro he
  have hl : up v = up s ∘ ρ := (same_colors_iff.mp he).1
  exact h ((congrArg enum hl).trans (enum_comp _ _))

theorem colours_right (s : Table q) (σ : Perm (Pos q)) (hl : left (s ∘ σ) = left s) :
    right (s ∘ σ) = right s := by
  have he := colors (s ∘ σ)
  rw [enum_comp,← colors,hl] at he
  exact add_left_cancel he

theorem signed_sum (s v : Table q) (F : Rows → ℂ) :
    signed s v F = ∑ σ : Perm (Pos q),
      (if SameColors (s ∘ σ) v then (1:ℂ) else 0) *
      (if Rising (s ∘ σ) then ε σ * F (labels (s ∘ σ)) else 0) := by
  unfold signed fibre
  by_cases hh : Rising v
  · rw [if_pos hh]
    apply sum_congr rfl
    intro σ _
    by_cases he : SameColors (s ∘ σ) v
    · rw [if_pos he,if_pos he,if_pos (he.rising.mpr hh),one_mul]
    rw [if_neg he,if_neg he,zero_mul]
  rw [if_neg hh]
  symm
  apply sum_eq_zero
  intro σ _
  by_cases he : SameColors (s ∘ σ) v
  · rw [if_neg (mt he.rising.mp hh),mul_zero]
  rw [if_neg he,zero_mul]

/-! ## Signed enumeration of the matching coefficients -/

theorem copies_term (s : Table q) (F : Rows → ℂ) (σ : Perm (Pos q)) :
    ∑ ρ : Perm (Fin q), ∑ π : Perm (Fin q),
      (if SameColors (s ∘ σ) (s ∘ both ρ π) then (1:ℂ) else 0) *
      (if Rising (s ∘ σ) then ε σ * F (labels (s ∘ σ)) else 0) =
      copies s s * summand (left s) s F σ := by
  simp only [← sum_mul]
  change copies s (s ∘ σ) * _ = _
  by_cases he : left (s ∘ σ) = left s
  · rw [copies_eq he (colours_right s σ he)]
    simp [summand,Fits,he]
  simp [copies_zero he,summand,Fits,he]

theorem normalize_alternant (s : Table q) (F : Rows → ℂ) :
    Fintype.card (Perm (Fin q)) * alternant s F = copies s s * moment (left s) s F := by
  rw [← double_alternant,moment,mul_sum]
  simp only [signed_sum]
  conv_lhs =>
    arg 2; ext ρ; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ ↦ copies_term s F σ

theorem alternant_zero (s : Table q) (F : Rows → ℂ) :
    alternant s F = 0 ↔ moment (left s) s F = 0 := by
  have hq : (Fintype.card (Perm (Fin q)):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he := congrArg (· = (0:ℂ)) (normalize_alternant s F)
  simpa only [mul_eq_zero,hq,copies_pos,or_false,false_or,eq_iff_iff] using he

end Upq.Aq.Pf

end
