import Mathlib.GroupTheory.Perm.Finite
import Upq.Aq.Virtual

/-! # Weyl alternation for an arbitrary ordered Levi

Upper and lower slots are indexed separately. The total set of slots
may have any finite labelling. Only lower slots must occur in the order
of their factors for the nested Laurent expansions.
-/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}

section
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable (R : α ⊕ Fin q ≃ β) (v : β → Cell)

def aboveSlots (i : α) := (v (R (.inl i))).1
def belowSlots (i : Fin q) := (v (R (.inr i))).1

structure Slots (I : Columns) (R : α ⊕ Fin q ≃ β) (v : β → Cell) : Prop where
  full : enum v = cells 0 I
  heads : enum (aboveSlots R v) = opens 0 I
  feet : enum (belowSlots R v) = closes 0 I
  sorted : Monotone (belowSlots R v)

def preserves (v : β → Cell) (σ : Perm β) := ∀ i, (v (σ i)).1 = (v i).1

def leviTerm (P : Laurent q) (k : ℤ) (f : ℤ → ℤ) (d : α → ℕ) (b : α → ℤ)
    (σ : Perm β) (Y : Torus q) :=
  rawTerm P Y (aboveSlots R v) (belowSlots R v)
    (fun i ↦ f (v (σ (R (.inl i)))).2 + k)
    (fun j ↦ f (v (σ (R (.inr j)))).2 + k) d b

def leviSum (P : Laurent q) (H : Weyl q) (k : ℤ) (f : ℤ → ℤ) (d : α → ℕ)
    (b : α → ℤ) (L : Multiset ℤ) :=
  ∑ σ : Perm β, if preserves v σ then ε σ * H.take L (leviTerm R v P k f d b σ) else 0

end

def sizeWeyl : Columns → ℕ
  | [] => 1
  | c :: I => Nat.factorial c.r * Nat.factorial c.s * sizeWeyl I

theorem sizeWeyl_pos (I : Columns) : 0 < sizeWeyl I := by
  induction I with
  | nil => exact Nat.zero_lt_one
  | cons c I ih => exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) ih

/-- The generalized Blattner formula followed by the compact and
finite-dimensional Weyl formulas. The undetermined sign accounts for
the choices of orders of slot labels and target exponents. -/
def TorusFormula (G : UnitaryPair p q) (P : Laurent q) (H : Weyl q)
    (C : Columns → ℤ → (ℤ → ℤ) → Virtual G) : Prop :=
  ∀ {I k f}, Signature I p q → Inflation f →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α ⊕ Fin q ≃ β) (v : β → Cell), Slots I R v →
      ∀ (d : α → ℕ) (L : Multiset ℤ) (b : α → ℤ), ShiftedTarget p L b →
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ E : Multiset ℤ, E.card = q →
          leviSum R v P H k f d b E =
            ε * (sizeWeyl I : ℂ) * (mult G L E (C I k f) : ℂ)

abbrev AllSlots (q h : ℕ) := Pos q ⊕ Fin h

def joinSlots (q h : ℕ) : Index q h ⊕ Fin q ≃ AllSlots q h :=
  ((sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (sumComm _ _))).trans
    (sumAssoc _ _ _).symm

def appendLabel (I : Columns) (w : Column) (s : Table q) : AllSlots q w.r → Cell :=
  Sum.elim s (fun i ↦ (I.length,line w.high i))

theorem enum_line (hw : w.s = 0) : enum (line (n := w.r) w.high) = w.entries := by
  apply (Multiset.Nodup.ext (Finset.univ.nodup.map (line_anti _).injective)
    (show w.entries.Nodup by rw [Column.entries_eq]; exact string_nodup _ _)).mpr
  intro x
  change x ∈ enum (line (n := w.r) w.high) ↔ _
  rw [mem_enum,line_mem hw]
  exact exists_congr fun _ ↦ eq_comm

theorem append_slots (hw : w.s = 0) (hs : Ordered I s) :
    Slots (I++[w]) (joinSlots q w.r) (appendLabel I w s) := by
  constructor
  · rw [enum_sum,cells_append,cells_cons,cells_nil,add_zero,zero_add]
    change enum s + enum (Prod.mk (I.length:ℤ) ∘ (line w.high : Fin w.r → ℤ)) = _
    rw [hs.array,← enum_map,enum_line hw]
    rfl
  · rw [enum_sum,opens_append,opens_cons,opens_nil,add_zero,zero_add]
    change left s + enum (fun _ : Fin w.r ↦ (I.length:ℤ)) = _
    rw [hs.heads,enum,Multiset.map_const',card_val,card_univ,Fintype.card_fin]
  · rw [closes_append,closes_cons,closes_nil,hw,Multiset.replicate_zero,add_zero,add_zero]
    exact hs.feet
  · exact hs.descend

/-! ## Separating the Weyl group on the last factor -/

theorem separate_last (hs : Layout I s) (w : Column) (π : Perm (AllSlots q w.r))
    (hπ : preserves (appendLabel I w s) π) :
    ∃ σ : Perm (Pos q), ∃ τ : Perm (Fin w.r), σ.sumCongr τ = π := by
  suffices π ∈ (Perm.sumCongrHom (Pos q) (Fin w.r)).range by
    obtain ⟨⟨σ,τ⟩,h⟩ := this
    exact ⟨σ,τ,h⟩
  apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  rintro _ ⟨i,rfl⟩
  have ht : (s i).1 < I.length := by simpa using (mem_cells (hs.mem i)).2.1
  have he := hπ (.inl i)
  cases h : π (.inl i) with
  | inl y => exact ⟨_,rfl⟩
  | inr z =>
    rw [h] at he
    exact (ht.ne' he).elim

theorem preserves_iff (I : Columns) (w : Column) (s : Table q)
    (σ : Perm (Pos q)) (τ : Perm (Fin w.r)) :
    preserves (appendLabel I w s) (σ.sumCongr τ) ↔ SameColors (s ∘ σ) s := by
  constructor
  · exact fun h ↦ funext (fun i ↦ h (.inl i))
  rintro h (i|j)
  · exact congrFun h i
  rfl

theorem leviTerm_append (I : Columns) (w : Column) (s : Table q)
    {σ : Perm (Pos q)} (hs : SameColors (s ∘ σ) s) (τ : Perm (Fin w.r))
    (P : Laurent q) (k : ℤ) (f : ℤ → ℤ) (b : Index q w.r → ℤ) :
    leviTerm (joinSlots q w.r) (appendLabel I w s) P k f (coordinates q w.r) b
      (σ.sumCongr τ) = term P I w k f (s ∘ σ) τ b := by
  obtain ⟨h₁,h₂⟩ := same_colors_iff.mp hs
  funext Y
  rw [term,upperTags,h₁,h₂,leviTerm]
  have hu : aboveSlots (joinSlots q w.r) (appendLabel I w s) = upperTags w.r I s := by
    funext i
    cases i <;> rfl
  have hv : (fun i ↦ f ((appendLabel I w s)
      ((σ.sumCongr τ) (joinSlots q w.r (.inl i)))).2 + k) =
      upperValues w k f (s ∘ σ) τ := by
    funext i
    cases i <;> rfl
  rw [hu,hv]
  rfl

theorem leviSum_append (hs : Layout I s) (w : Column) (P : Laurent q) (H : Weyl q)
    (k : ℤ) (f : ℤ → ℤ) (b : Index q w.r → ℤ) (L : Multiset ℤ) :
    leviSum (joinSlots q w.r) (appendLabel I w s) P H k f (coordinates q w.r) b L =
      eulerSum P H I w k f s b L := by
  let F (σ : Perm (Pos q)) (τ : Perm (Fin w.r)) :=
    ε σ * ε τ * H.take L (term P I w k f (s ∘ σ) τ b)
  let good (a : Perm (Pos q) × Perm (Fin w.r)) := SameColors (s ∘ a.1) s
  have he : eulerSum P H I w k f s b L =
      ∑ a : Perm (Pos q) × Perm (Fin w.r) with good a, F a.1 a.2 := by
    rw [sum_filter,Fintype.sum_prod_type,eulerSum]
    apply sum_congr rfl
    intro σ _
    by_cases h : SameColors (s ∘ σ) s <;> simp only [good,h,if_true,if_false,sum_const_zero,F]
  rw [he,leviSum,← sum_filter]
  symm
  refine sum_bij (fun a _ ↦ a.1.sumCongr a.2) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(preserves_iff _ _ _ _ _).mpr (mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ h ↦ Perm.sumCongrHom_injective h
  · intro π hπ
    have hh := (mem_filter.mp hπ).2
    obtain ⟨σ,τ,rfl⟩ := separate_last hs w π hh
    exact ⟨(σ,τ),mem_filter.mpr ⟨mem_univ _,(preserves_iff _ _ _ _ _).mp hh⟩,rfl⟩
  intro a ha
  have h : SameColors (s ∘ a.1) s := (mem_filter.mp ha).2
  rw [ε_sum,leviTerm_append _ _ _ h]

section
/-! ## The translated compact multiplicity and the sum over matchings -/

variable {P : Laurent q} {H : Weyl q} {C : Columns → ℤ → (ℤ → ℤ) → Virtual G}

/-- The signed matching sum has one common, nonzero normalization for
all lower types. Occurrences in the matching sum are distinguished. -/
theorem TorusFormula.matchings (T : TorusFormula G P H C) (hi : Signature I q q)
    (hw : Cover p q I w k) (hs : Ordered I s) (hf : Inflation f) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ E : Multiset ℤ, E.card = q →
      (mult G (tested w q f) E (C (I++[w]) k f) : ℂ) =
        a * Character H.K (originAt p q k) f I s E := by
  obtain ⟨d,hd,h⟩ := T (k := k) (hw.signature hi) hf _ _ (append_slots hw.pure hs)
    (coordinates q w.r) _ _ (tested_shifted hw.count hf)
  have hd' : d ≠ 0 := by rcases hd with rfl|rfl <;> norm_num
  have ho : (sizeWeyl (I++[w]) : ℂ) ≠ 0 := by exact_mod_cast (sizeWeyl_pos _).ne'
  have hq : (Fintype.card (Perm (Fin q)):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let m := (Fintype.card (Perm (Fin q)):ℂ) * (d * (sizeWeyl (I++[w]) : ℂ))
  have hm : m ≠ 0 := mul_ne_zero hq (mul_ne_zero hd' ho)
  refine ⟨(scalar w I s * copies s s) / m,
    div_ne_zero (mul_ne_zero (scalar_ne _ _ _) (copies_pos s)) hm,fun E he ↦ ?_⟩
  have eq := h E he
  rw [leviSum_append hs.array,evaluate_euler _ _ hw hs.array hf he] at eq
  rw [div_mul_eq_mul_div,eq_div_iff hm,mul_comm _ m,Character,← hs.heads]
  let F := contribution H.K (originAt p q k) f E
  change _ = scalar w I s * copies s s * moment (left s) s F
  rw [mul_assoc (scalar w I s),← normalize_alternant]
  unfold m
  rw [mul_assoc,← eq]
  ring

theorem TorusFormula.character (T : TorusFormula G P H C) (hi : Signature I q q)
    (hw : Cover p q I w k) (hs : Ordered I s) (hf : Inflation f) (he : E.card = q) :
    mult G (tested w q f) E (C (I++[w]) k f) ≠ 0 ↔
      Character H.K (originAt p q k) f I s E ≠ 0 := by
  obtain ⟨a,ha,h⟩ := T.matchings hi hw hs hf
  rw [← Int.cast_ne_zero (α := ℂ),h E he,mul_ne_zero_iff,and_iff_right ha]
end

end Upq.Aq.Pf

end
