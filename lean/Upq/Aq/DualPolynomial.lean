import Upq.Aq.Least

/-! # Edges crossing one or two successive cuts -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}

def tally {α : Type} [Fintype α] (P : α → Prop) : ℤ := ∑ i, if P i then 1 else 0

theorem tally_zero [Fintype α] {P : α → Prop} : tally P = 0 ↔ ∀ i, ¬ P i := by
  simp [tally,sum_boole,card_eq_zero,filter_eq_empty_iff]

theorem tally_enum [Fintype α] (f : α → ℤ) (r : ℤ) :
    tally (fun i ↦ f i < r) = ((enum f).filter (· < r)).card := by
  simp [tally,enum,Multiset.filter_map,← Finset.filter_val]
  convert sum_boole (R := ℤ) (fun i ↦ f i < r) univ using 1
  all_goals congr!

theorem Matches.upper (h : Matches (U ++ V) s) :
    tally (fun i ↦ (upperAt s i).1 < U.length) = Aq.upper U := by
  rw [tally_enum (fun i ↦ (upperAt s i).1),show enum _ = opens 0 (U ++ V) from h.2.1,
    opens_append,zero_add,Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun _ h ↦ by simpa using (mem_opens h).2),
    Multiset.filter_eq_nil.mpr (fun _ h ↦ not_lt.mpr (mem_opens h).1),add_zero,opens_card]

theorem Matches.lower (h : Matches (U ++ V) s) :
    tally (fun i ↦ (lowerAt s i).1 < U.length) = Aq.lower U := by
  rw [tally_enum (fun i ↦ (lowerAt s i).1),show enum _ = closes 0 (U ++ V) from h.right,
    closes_append,zero_add,Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun _ h ↦ by simpa using (mem_closes h).2),
    Multiset.filter_eq_nil.mpr (fun _ h ↦ not_lt.mpr (mem_closes h).1),add_zero,closes_card]

def Pass (a b : ℤ) (s : Table q) (i : Fin q) : Prop :=
  (upperAt s i).1 < a ∧ b ≤ (lowerAt s i).1

def Bypass (a : ℤ) (s : Table q) := Pass a (a+1) s

theorem Rising.pass (h : Rising s) (hh : a ≤ b ∧ b ≤ a+1) :
    tally (Pass a b s) =
    tally (fun i ↦ (upperAt s i).1 < a) - tally (fun i ↦ (lowerAt s i).1 < b) := by
  unfold tally Pass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have := h i
  split_ifs <;> omega

theorem Matches.cross (h : Matches (U ++ V) s) :
    tally (Pass U.length U.length s) = excess U := by
  rw [h.2.2.pass (by omega),h.upper,h.lower,excess]

theorem Matches.bypass (h : Matches (U ++ c :: V) s) :
    tally (Bypass U.length s) = excess U - c.s := by
  have hh : Matches ((U ++ [c]) ++ V) s := by simpa
  have hl := hh.lower
  simp only [List.length_append,List.length_cons,List.length_nil,Aq.lower_append,
    lower_cons,lower_nil,add_zero,Nat.cast_add,Nat.cast_one,zero_add] at hl
  rw [Bypass,h.2.2.pass (by omega),h.upper,hl,excess]
  omega

theorem Layout.before (h : Layout (U ++ V) s) (i : Pos q) (hi : (s i).1 < U.length) :
    ∃ c ∈ U, (s i).2 ∈ c.entries := by
  have hm := h.mem i
  rw [cells_append,zero_add,Multiset.mem_add] at hm
  exact (mem_cells (hm.resolve_right (fun hx ↦ (not_lt.mpr (mem_cells hx).1 hi)))).2.2

theorem Layout.after (h : Layout (U ++ V) s) (i : Pos q) (hi : (U.length:ℤ) ≤ (s i).1) :
    ∃ c ∈ V, (s i).2 ∈ c.entries := by
  have hm := h.mem i
  rw [cells_append,zero_add,Multiset.mem_add] at hm
  exact (mem_cells (hm.resolve_left (fun hx ↦ not_lt.mpr hi (by simpa using (mem_cells hx).2.1)))).2.2

theorem Layout.middle (h : Layout (U ++ c :: V) s) (i : Pos q)
    (hi : (s i).1 = U.length) : (s i).2 ∈ c.entries := by
  have hm := h.mem i
  rw [cells_append,zero_add,cells_cons,Multiset.mem_add,Multiset.mem_add] at hm
  rcases hm with h|h|h
  · have := (mem_cells h).2.1; omega
  · obtain ⟨x,hx,he⟩ := Multiset.mem_map.mp h
    rw [← he]; exact hx
  have := (mem_cells h).1
  omega

theorem edge_mem (s : Table q) (i : Fin q) : edge s i ∈ labels s :=
  mem_enum.mpr ⟨i,rfl⟩

theorem Criterion.counts (A : Criterion) : PrefixCounts := by
  constructor
  · intro D U V t hg ha hu hv
    obtain ⟨s,h,hs⟩ := A.witness hg
    rw [← h.cross,tally_zero]
    rintro i ⟨h₁,h₂⟩
    obtain ⟨c,hc,he⟩ := h.1.before (.inl i) h₁
    obtain ⟨d,hd,hf⟩ := h.1.after (.inr i) h₂
    have hx := (hu c hc).trans (Column.mem_entries.mp he).1
    have hy := lt_of_le_of_lt (Column.mem_entries.mp hf).2 (hv d hd)
    have he' := ha _ (hs ▸ edge_mem s i)
    simp only [edge,upperAt,lowerAt,pair] at he'
    omega
  intro D U V t hg ha hu
  obtain ⟨s,h,hs⟩ := A.witness hg
  suffices (Aq.lower U : ℤ) = 0 by omega
  rw [← h.lower,tally_zero]
  intro i hi
  obtain ⟨c,hc,he⟩ := h.1.before (.inl i) (lt_trans (h.2.2 i) hi)
  obtain ⟨d,hd,hf⟩ := h.1.before (.inr i) hi
  have hx := (hu c hc).trans (Column.mem_entries.mp he).1
  have hy := (hu d hd).trans (Column.mem_entries.mp hf).1
  have he' := ha _ (hs ▸ edge_mem s i)
  simp only [edge,upperAt,lowerAt,pair,Angular.Row.γ] at he'
  omega

/-! ## Fixed margins and the exclusion of long edges -/

def margin (D : Rows) (a : ℤ) : ℤ := ((endpoints D).map (step a)).sum

@[simp] theorem margin_zero (a : ℤ) : margin 0 a = 0 := by simp [margin,endpoints]
@[simp] theorem margin_cons (x : Angular.Row) (D : Rows) (a) :
    margin (x ::ₘ D) a = step a x.u + step a x.v + margin D a := by
  simp [margin,add_assoc,ends_cons]

theorem step_le_one (a x : ℤ) : step a x ≤ 1 := by unfold step; split <;> simp

theorem rect_bound (D : Rows) (a b : ℤ) : rect D a b ≤ margin D a := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons x D ih =>
    rw [rect_cons,margin_cons]
    apply add_le_add _ ih
    exact add_le_add (mul_le_of_le_one_right (step_nonneg _ _) (step_le_one _ _))
      (mul_le_of_le_one_right (step_nonneg _ _) (step_le_one _ _))

theorem across (hle : a ≤ b+1) : Across D a b ↔ rect D (b+1) a = margin D (b+1) := by
  induction D using Multiset.induction_on with
  | empty => simp [Across]
  | @cons x D ih =>
    rw [show Across (x ::ₘ D) a b ↔ (x.v < a → x.u ≤ b) ∧ Across D a b from
        Multiset.forall_mem_cons,ih,rect_cons,margin_cons]
    have := x.valid
    have hb := rect_bound D (b+1) a
    by_cases hu : x.u ≤ b
    · simp [step,show ¬ b+1 ≤ x.u by omega,show ¬ b+1 ≤ x.v by omega,hu]
    by_cases hv : a ≤ x.v
    · simp [step,hv,show a ≤ x.u by omega,not_lt.mpr hv]
    simp [step,hv,show ¬b+1 ≤ x.v by omega,show b+1 ≤ x.u by omega,hu,lt_of_not_ge hv]
    omega

theorem Least.across (h : Least I D) (hs : Support I S) (hle : a ≤ b+1)
    (ha : Across D a b) : Across S a b := by
  have he : margin D (b+1) = margin S (b+1) := by
    rw [margin,margin,← h.supp.ends,← hs.ends]
  apply (Pf.across hle).mpr
  exact le_antisymm (rect_bound _ _ _) ((he.symm.trans ((Pf.across hle).mp ha).symm).trans_le
    (h.le _ hs _ _))

theorem step_neg (a x : ℤ) : step a (-x) = 1 - step (1-a) x := by
  unfold step; split_ifs <;> omega

theorem rect_dual (D : Rows) (a b : ℤ) :
    rect (Angular.dual D) a b = 2*(D.card:ℤ) - margin D (1-a) - margin D (1-b)
      + rect D (1-a) (1-b) := by
  induction D using Multiset.induction_on with
  | empty => simp [Angular.dual]
  | @cons x D ih =>
    rw [show Angular.dual (x ::ₘ D) = x.dual ::ₘ Angular.dual D from Multiset.map_cons _ _ _,
      rect_cons,ih,margin_cons,margin_cons,rect_cons]
    simp only [Angular.Row.dual,step_neg,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem Precedes.dual (h : Precedes D S) (he : endpoints D = endpoints S) :
    Precedes (Angular.dual D) (Angular.dual S) := by
  have hn := congrArg Multiset.card he
  simp [endpoints] at hn
  have hn' : D.card = S.card := by omega
  intro a b
  rw [rect_dual,rect_dual,margin,margin,he,hn']
  exact add_le_add_right (h _ _) _

/-! ## Reflection of the array -/

def mirror (c : Column) : Column := ⟨c.s,c.r,-c.high,by have := c.pos; omega⟩
def reflect (I : Columns) : Columns := (I.map mirror).reverse

@[simp] theorem mirror_low (c : Column) : (mirror c).low = -c.high := rfl
@[simp] theorem mirror_high (c : Column) : (mirror c).high = -c.low := by
  simp only [mirror,Column.high,Column.size,Nat.cast_add]
  omega

@[simp] theorem mirror_mirror (c : Column) : mirror (mirror c) = c := by
  have he := mirror_high c
  unfold mirror at he ⊢
  simp [he]

@[simp] theorem reflect_reflect (I : Columns) : reflect (reflect I) = I := by
  simp [reflect,List.map_reverse,Function.comp_def]

theorem reflect_adm (h : Admissible I) : Admissible (reflect I) := by
  rw [admissible_iff,reflect,List.pairwise_reverse,List.pairwise_map]
  refine (admissible_iff.mp h).imp ?_
  intro i j hij
  simp only [Column.Before,mirror_low,mirror_high] at *
  omega

theorem mirror_entries (c : Column) :
    (mirror c).entries = c.entries.map (fun x ↦ -x) := by
  apply (Multiset.Nodup.ext (string_nodup _ _) ((string_nodup _ _).map neg_injective)).mpr
  intro x
  change x ∈ (mirror c).entries ↔ x ∈ c.entries.map (fun x ↦ -x)
  rw [Column.mem_entries,mirror_low,mirror_high,Multiset.mem_map]
  constructor
  · intro h
    exact ⟨-x,Column.mem_entries.mpr (by omega),neg_neg _⟩
  rintro ⟨z,hz,rfl⟩
  have := Column.mem_entries.mp hz
  omega

def turn (t : ℤ) (z : Cell) : Cell := (t-z.1,-z.2)

theorem reflect_cells (I : Columns) (a b : ℤ) :
    cells a (reflect I) = (cells b I).map (turn (a+b+I.length-1)) ∧
    opens a (reflect I) = (closes b I).map (fun i ↦ a+b+I.length-1-i) := by
  induction I generalizing b with
  | nil => simp [reflect]
  | cons c I ih =>
    obtain ⟨hc,ho⟩ := ih (b+1)
    have hr : reflect (c :: I) = reflect I ++ [mirror c] := by simp [reflect]
    have hn : (reflect I).length = I.length := by simp [reflect]
    have ht : a + b + ↑(c :: I).length - 1 = a + (b+1) + I.length - 1 := by
      rw [List.length_cons]; omega
    have he : a + (b+1) + (I.length:ℤ) - 1 - b = a + I.length := by omega
    rw [hr,cells_append,opens_append,hn,hc,ho,ht]
    constructor
    · simp only [cells_cons,cells_nil,add_zero,Multiset.map_add,stripe,mirror_entries,
        Multiset.map_map,Function.comp_def,turn,he]
      rw [add_comm]
    simp only [opens_cons,opens_nil,closes_cons,add_zero,Multiset.map_add,Multiset.map_replicate,
      he,(show (mirror c).r = c.s from rfl)]
    rw [add_comm]

theorem flip_pair (x y : ℤ) : pair (-y) (-x) = (pair x y).dual := by
  apply Angular.Row.ext <;> simp only [pair,Angular.Row.dual] <;> omega

def swapSides (q : ℕ) : Perm (Pos q) := sumComm _ _

def reverseTable (t : ℤ) (s : Table q) : Table q := turn t ∘ s ∘ swapSides q

theorem turn_labels (t : ℤ) (s : Table q) : labels (reverseTable t s) = Angular.dual (labels s) := by
  rw [Angular.dual,labels,labels,enum_map]
  apply congrArg enum
  funext i
  exact flip_pair _ _

theorem Layout.reflected (h : Layout I s) :
    Layout (Pf.reflect I) (turn (I.length - 1) ∘ s) := by
  rw [Layout,← enum_map,h,(reflect_cells I 0 0).1,zero_add,zero_add]

theorem Layout.turn_fits (h : Layout I s) : Fits (opens 0 (reflect I)) (reverseTable (I.length - 1) s) ↔
    Fits (opens 0 I) s := by
  have hr : left (reverseTable (I.length-1) s) =
      (right s).map (fun j ↦ (I.length:ℤ)-1-j) := by rw [right,enum_map]; rfl
  have he := colors s
  rw [h,cells_fst] at he
  have heq : right s = closes 0 I ↔ left s = opens 0 I := by
    constructor
    · intro g; rw [g] at he; exact add_right_cancel he
    intro g; rw [g] at he; exact add_left_cancel he
  have hf : Function.Injective (fun j : ℤ ↦ (I.length:ℤ)-1-j) := by intro i j he; exact sub_right_inj.mp he
  rw [Fits,Fits,hr,(reflect_cells I 0 0).2,zero_add,zero_add,
    (Multiset.map_injective hf).eq_iff,heq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  change (I.length:ℤ)-1-(lowerAt s i).1 < (I.length:ℤ)-1-(upperAt s i).1 ↔ _
  omega

/-! ## Duality for the polynomial criterion -/

theorem Layout.turn_coeff (h : Layout I s) (D : Rows) :
    coeff (opens 0 (reflect I)) (turn (I.length - 1) ∘ s) (Angular.dual D) =
      coeff (opens 0 I) s D * ε (swapSides q) := by
  unfold coeff moment
  rw [← Equiv.sum_comp (Equiv.mulRight (swapSides q)),sum_mul]
  apply sum_congr rfl
  intro σ _
  have he : Function.Injective Angular.dual := Function.LeftInverse.injective dual_dual
  unfold summand
  change (if Fits (opens 0 (reflect I)) (reverseTable (I.length-1) (s ∘ σ))
    then ε (σ * swapSides q) * delta (Angular.dual D) (labels (reverseTable (I.length-1) (s ∘ σ)))
    else 0) = _
  rw [(h.permute σ).turn_fits,ε_mul,turn_labels]
  simp only [delta,he.eq_iff]
  split <;> ring

theorem Support.dual (h : Support I D) : Support (reflect I) (Angular.dual D) := by
  obtain ⟨n,s,hs,hc⟩ := h
  exact hs.reflected.support.mpr (by rw [hs.turn_coeff]; exact mul_ne_zero hc (ε_ne _))

theorem Least.dual (h : Least I D) : Least (reflect I) (Angular.dual D) := by
  refine ⟨h.supp.dual,?_⟩
  intro S hs
  have hh := hs.dual
  rw [reflect_reflect] at hh
  have he := (h.le _ hh).dual (h.supp.ends.symm.trans hh.ends)
  rwa [dual_dual] at he

theorem Criterion.dual (A : Criterion) {x : Band} (hg : Encoded (Angular.dual D) [x.flip]) :
    Encoded D [x] := by
  obtain ⟨I,hg,hx⟩ := hg
  have hf := (A.least hg).dual.gives A (reflect_adm hg.adm)
  rw [dual_dual] at hf
  refine ⟨_,hf,?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  obtain ⟨d,hd,hd'⟩ := List.mem_map.mp (hx z.flip (by simp))
  rw [bands,reflect]
  apply List.mem_map.mpr
  refine ⟨mirror d,List.mem_reverse.mpr (List.mem_map.mpr ⟨_,hd,rfl⟩),?_⟩
  have e : (mirror d).band = d.band.flip := by simp [Column.band,Band.flip]
  rw [e,hd']
  simp [Band.flip]

end Upq.Aq.Pf

end
