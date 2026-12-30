import Upq.RowMatching
import Upq.Aq.Stages
import Upq.Aq.CompactStrings

/-! # Enumerations and the restored entries on the Levi factors -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open scoped Classical
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J : Columns} {c d : Column} {k δ : ℤ} {α β γ : Type}

section
variable {a b : ℤ}

section
variable [Fintype α] [Fintype β]

def enum (f : α → γ) : Multiset γ := univ.val.map f

@[simp] theorem enum_card (f : α → γ) : (enum f).card = Fintype.card α := by simp [enum]
@[simp] theorem mem_enum {f : α → γ} {z : γ} : z ∈ enum f ↔ ∃ i, f i = z := by simp [enum]

omit [Fintype β] in
theorem enum_map (g : γ → β) (f : α → γ) : (enum f).map g = enum (g ∘ f) :=
  Multiset.map_map _ _ _

theorem enum_comp (e : β ≃ α) (f : α → γ) : enum (f ∘ e) = enum f := by
  rw [enum,enum,← Multiset.map_map,Multiset.map_univ_val_equiv]

theorem enum_count [DecidableEq γ] (f : α → γ) (z : γ) :
    (enum f).count z = Fintype.card {i // f i = z} := by
  rw [Fintype.card_subtype,enum,Multiset.count_map,Finset.card,Finset.filter_val]
  simp only [eq_comm]

theorem enum_sum (f : α ⊕ β → γ) :
    enum f = enum (f ∘ Sum.inl) + enum (f ∘ Sum.inr) :=
  Multiset.map_disjSum f

theorem enum_equiv {f : α → γ} {g : β → γ} (h : enum f = enum g) :
    ∃ e : β ≃ α, g = f ∘ e := by
  obtain ⟨e,he⟩ := Angular.match_entries h.symm
  exact ⟨e,(funext he).symm⟩

theorem enum_ofFn (f : Fin n → γ) : enum f = (List.ofFn f : Multiset γ) :=
  Fin.univ_val_map f

theorem enumerate (s : Multiset γ) (h : s.card = Fintype.card α) :
    ∃ f : α → γ, enum f = s := by
  classical
  have he : Fintype.card α = Fintype.card (Fin s.toList.length) := by simp [h]
  refine ⟨s.toList.get ∘ Fintype.equivOfCardEq he,?_⟩
  rw [enum_comp,enum_ofFn,List.ofFn_get,Multiset.coe_toList]

end

abbrev Cell := ℤ × ℤ
abbrev Pos (q : ℕ) := Fin q ⊕ Fin q
abbrev Table (q : ℕ) := Pos q → Cell

def stripe (a : ℤ) (c : Column) : Multiset Cell := c.entries.map (Prod.mk a)
def cells (a : ℤ) : Columns → Multiset Cell
  | [] => 0
  | c :: I => stripe a c + cells (a+1) I

def opens (a : ℤ) : Columns → Multiset ℤ
  | [] => 0
  | c :: I => Multiset.replicate c.r a + opens (a+1) I

def closes (a : ℤ) : Columns → Multiset ℤ
  | [] => 0
  | c :: I => Multiset.replicate c.s a + closes (a+1) I

open Multiset

@[simp] theorem cells_nil : cells a [] = 0 := rfl
@[simp] theorem opens_nil : opens a [] = 0 := rfl
@[simp] theorem closes_nil : closes a [] = 0 := rfl
@[simp] theorem cells_cons : cells a (c :: I) = stripe a c + cells (a+1) I := rfl
@[simp] theorem opens_cons : opens a (c :: I) = Multiset.replicate c.r a + opens (a+1) I := rfl
@[simp] theorem closes_cons : closes a (c :: I) = Multiset.replicate c.s a + closes (a+1) I := rfl

theorem cells_append (a : ℤ) (I J : Columns) :
    cells a (I ++ J) = cells a I + cells (a+I.length) J := by
  induction I generalizing a with
  | nil => simp
  | cons c I ih =>
    rw [List.cons_append,cells_cons,ih,cells_cons,List.length_cons]
    rw [show a+1+(I.length:ℤ) = a+↑(I.length+1:ℕ) by omega,add_assoc]

theorem opens_append (a : ℤ) (I J : Columns) :
    opens a (I ++ J) = opens a I + opens (a+I.length) J := by
  induction I generalizing a with
  | nil => simp
  | cons c I ih =>
    rw [List.cons_append,opens_cons,ih,opens_cons,List.length_cons]
    rw [show a+1+(I.length:ℤ) = a+↑(I.length+1:ℕ) by omega,add_assoc]

theorem closes_append (a : ℤ) (I J : Columns) :
    closes a (I ++ J) = closes a I + closes (a+I.length) J := by
  induction I generalizing a with
  | nil => simp
  | cons c I ih =>
    rw [List.cons_append,closes_cons,ih,closes_cons,List.length_cons]
    rw [show a+1+(I.length:ℤ) = a+↑(I.length+1:ℕ) by omega,add_assoc]

@[simp] theorem cells_card (a : ℤ) (I : Columns) : (cells a I).card = rank I := by
  induction I generalizing a <;> simp_all [stripe]
@[simp] theorem opens_card (a : ℤ) (I : Columns) : (opens a I).card = upper I := by
  induction I generalizing a <;> simp_all
@[simp] theorem closes_card (a : ℤ) (I : Columns) : (closes a I).card = lower I := by
  induction I generalizing a <;> simp_all

@[simp] theorem cells_fst (a : ℤ) (I : Columns) :
    (cells a I).map Prod.fst = opens a I + closes a I := by
  induction I generalizing a with
  | nil => simp
  | cons c I ih =>
    have h : (stripe a c).map Prod.fst = replicate c.r a + replicate c.s a := by
      simp [stripe,Multiset.map_map,Column.size,
        Multiset.replicate_add]
    rw [cells_cons,map_add,h,ih,opens_cons,closes_cons]
    ac_rfl

@[simp] theorem cells_snd (a : ℤ) (I : Columns) :
    (cells a I).map Prod.snd = entries I := by
  induction I generalizing a <;> simp_all [stripe]

theorem mem_cells {z : Cell} (hz : z ∈ cells a I) :
    a ≤ z.1 ∧ z.1 < a+I.length ∧ ∃ c ∈ I, z.2 ∈ c.entries := by
  induction I generalizing a with
  | nil => simp at hz
  | cons c I ih =>
    rw [List.length_cons]
    rcases mem_add.mp hz with h|h
    · obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp h
      exact ⟨le_rfl,by dsimp; omega,c,by simp,hv⟩
    obtain ⟨h₁,h₂,d,hd,hv⟩ := ih h
    exact ⟨by omega,by omega,d,List.mem_cons_of_mem _ hd,hv⟩

theorem mem_opens {x : ℤ} (h : x ∈ opens a I) : a ≤ x ∧ x < a+I.length := by
  have he : x ∈ (cells a I).map Prod.fst := by rw [cells_fst]; exact mem_add.mpr (.inl h)
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp he
  exact ⟨(mem_cells hz).1,(mem_cells hz).2.1⟩

theorem mem_closes {x : ℤ} (h : x ∈ closes a I) : a ≤ x ∧ x < a+I.length := by
  have he : x ∈ (cells a I).map Prod.fst := by rw [cells_fst]; exact mem_add.mpr (.inr h)
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp he
  exact ⟨(mem_cells hz).1,(mem_cells hz).2.1⟩

theorem cells_nodup (a : ℤ) (I : Columns) : (cells a I).Nodup := by
  induction I generalizing a with
  | nil => simp
  | cons c I ih =>
    rw [cells_cons,Multiset.nodup_add]
    refine ⟨?_,ih _,Multiset.disjoint_left.mpr ?_⟩
    · exact (Multiset.nodup_map_iff_of_injective (f := Prod.mk a)
        (by intro x y h; simpa using h)).mpr (string_nodup c.low c.size)
    intro z hz hm
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
    have := (mem_cells hm).1
    simp at this
end

section
/-! ## The free abelian group on simple Harish–Chandra modules -/

open Langlands.RealCoveringGroups

abbrev SimpleObject (G : UnitaryPair p q) :=
  {X : Representations.{0} G.pair //
    X.IsHarishChandra ∧ X.IsIrreducible}

abbrev Class (G : UnitaryPair p q) := Quot (fun X Y : SimpleObject G ↦ Nonempty (X.val ≅ Y.val))

abbrev Virtual (G : UnitaryPair p q) := Class G →₀ ℤ

def singletonClass (G : UnitaryPair p q) (X : SimpleObject G) : Virtual G :=
  Finsupp.single (Quot.mk _ X) 1

abbrev Projectors (G : UnitaryPair p q) :=
  ℕ → Multiset ℤ → Virtual G →+ Virtual G

abbrev Cohomological (G : UnitaryPair p q) :=
  Columns → ℤ → (ℤ → ℤ) → Virtual G
end

end Upq.Aq.Pf

end
