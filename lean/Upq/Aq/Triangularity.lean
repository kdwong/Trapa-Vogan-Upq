import Upq.Aq.ColumnRuns

/-! # The covering string and the real Langlands quotient -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}

def Induced (G : UnitaryPair p q) (I : Columns) (w : Column) (k : ℤ)
    (X : Representations.{0} G.pair) : Prop :=
  Induces G (shift k (I ++ [w])) X

theorem covered (hw : Encloses w I) {x} (hx : x ∈ entries I) : x ∈ w.entries := by
  induction I with
  | nil => simp at hx
  | cons c I ih =>
    rw [entries_cons,Multiset.mem_add] at hx
    rcases hx with hc|hi
    · have h := hw c (by simp)
      exact Column.mem_entries.mpr ⟨h.1.trans (Column.mem_entries.mp hc).1,
        (Column.mem_entries.mp hc).2.trans h.2⟩
    exact ih (fun d h ↦ hw d (List.mem_cons_of_mem _ h)) hi

theorem bounds (hw : Cover p q I w k) {x} (hx : x ∈ entries I) :
    (q:ℤ) ≤ x+k ∧ x+k < (q:ℤ)+w.r := by
  have hh := Column.mem_entries.mp (covered hw.contains hx)
  rw [Column.high,Column.size,hw.pure,add_zero] at hh
  have := hw.low
  omega

theorem shift_last (hw : Cover p q I w k) :
    entries (shift k (I ++ [w])) = translateEntries k (entries I) + string (q:ℤ) w.r := by
  rw [entries_shift,entries_append,entries_cons,entries_nil,add_zero,Multiset.map_add]
  change translateEntries k (entries I) + translateEntries k w.entries = _
  rw [Column.entries_eq,translate_string,hw.low,Column.size,hw.pure,add_zero]

theorem window (hw : Cover p q I w k) :
    Window q w.r (entries (shift k (I ++ [w]))) := by
  rw [shift_last hw]
  intro x hx
  rcases Multiset.mem_add.mp hx with he|he
  · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp he
    exact bounds hw hy
  exact mem_string.mp he

theorem bounded (hw : Cover p q I w k) (he : entries I = endpoints D) :
    Bounded D (originAt p q k) w.r := by
  intro x hx
  have hu := bounds hw (x := x.u) (by rw [he]; exact Multiset.mem_add.mpr (.inl
    (Multiset.mem_map.mpr ⟨_,hx,rfl⟩)))
  have hv := bounds hw (x := x.v) (by rw [he]; exact Multiset.mem_add.mpr (.inr
    (Multiset.mem_map.mpr ⟨_,hx,rfl⟩)))
  have := hw.count
  rw [abs_lt,Angular.Row.γ,originAt]
  omega

theorem real_label (hi : Square q I) (hw : Cover p q I w k) (hx : Induced G I w k X)
    (hn : Nontrivial X.V) :
    ∃ D, D.card = q ∧ entries I = endpoints D ∧
        Represents G X D (originAt p q k) ∧
        ∀ A : Order q, A.Presents D → Nonempty (LargeFlag G X A (originAt p q k)) := by
  have hs := Induces.spectrum hx
  obtain ⟨hc,hir⟩ := Aq.External.mediocre ((hw.signature hi.sig).shift k)
    ((hw.admissible hi.adm).shift k) hx hn
  have hr : originAt p q k + 2*(-k) = 1 - (p+q:ℕ) := by unfold originAt; omega
  obtain ⟨D,hq,_,he,hf⟩ := large_flag hc hir hs hw.count.symm (window hw) hr
  rw [shift_last hw,neg_neg] at he
  refine ⟨D,hq,translateEntries_inj _ (add_right_cancel he),⟨hq,?_⟩,hf⟩
  intro A ha
  obtain ⟨F⟩ := hf A ha
  exact F.correspondence ha

/-! ## Recognition with a prescribed list of pairs -/

theorem flag_exists (G : UnitaryPair p q) (hp : p = q+h) (hb : Bounded D r h)
    (ha : A.Presents D) : ∃ Y, Nonempty (LargeFlag G Y A r) := by
  have hγ := translate_antitone ha.2.1 r
  have hb' := hb.angular ha
  obtain ⟨M,F,hpict,ho⟩ := A.flag_lowest G hp hγ hb' ha.2.2
  obtain ⟨C,_,hr,_⟩ := id hpict
  obtain ⟨Z⟩ := UnitaryPair.some_quotient F.hc (Picture.occurs hr F.hc hγ)
  exact ⟨Z.Y,⟨M,F,hpict,Z,rfl,hγ,ho,by simpa [hp] using hb'⟩⟩

theorem prescribed (hi : Square q I) (hw : Cover p q I w k) (he : entries I = endpoints D)
    (hx : Produces G (I ++ [w]) D k) (ha : A.Presents D) :
    ∃ Y, Induced G I w k Y ∧ Nonempty (LargeFlag G Y A (originAt p q k)) := by
  obtain ⟨X,hx,hrep⟩ := hx
  obtain ⟨hc,hir⟩ := Aq.External.mediocre ((hw.signature hi.sig).shift k)
    ((hw.admissible hi.adm).shift k) hx (HC_nonzero hrep.nontrivial)
  obtain ⟨Y,⟨F⟩⟩ := flag_exists G hw.count.symm (bounded hw he) ha
  obtain ⟨U⟩ := hrep.2 A ha
  obtain ⟨V⟩ := F.correspondence ha
  obtain ⟨e,_⟩ := U.compare V ha
  have hy : Y.IsHarishChandra := F.target ▸ F.Z.hc
  have hj : Y.IsIrreducible := F.target ▸ F.Z.simple
  obtain ⟨g⟩ := recognize hc hir hy hj hrep.nontrivial
    ((((W G X).adjustment _).trans e).comp ((W G Y).adjustment _).symm (by ring))
  exact ⟨Y,hx.transport g.symm,⟨F⟩⟩

/-! ## Lower weights, convex tests and the fixed endpoint contribution -/

def angle (r : ℤ) (f : ℤ → ℤ) (x : Angular.Row) := f x.u + f x.v + r
def sums (r : ℤ) (f : ℤ → ℤ) (D : Rows) := D.map (angle r f)
def tail (L : Multiset ℤ) (t : ℤ) := (L.map fun x ↦ max 0 (x-t)).sum
def energy (L : Multiset ℤ) := (L.map fun x ↦ x^2).sum

@[simp] theorem sums_card (D : Rows) (r : ℤ) (f) : (sums r f D).card = D.card := by simp [sums]
@[simp] theorem sums_zero (r : ℤ) (f) : sums r f 0 = 0 := by simp [sums]
@[simp] theorem sums_cons (x : Angular.Row) (D : Rows) (r : ℤ) (f) :
    sums r f (x ::ₘ D) = angle r f x ::ₘ sums r f D := Multiset.map_cons _ _ _

@[simp] theorem energy_zero : energy 0 = 0 := by simp [energy]
@[simp] theorem energy_cons (a : ℤ) (L : Multiset ℤ) :
    energy (a ::ₘ L) = a^2 + energy L := by simp [energy]
@[simp] theorem tail_zero (t) : tail 0 t = 0 := by simp [tail]
@[simp] theorem tail_cons (a : ℤ) (L : Multiset ℤ) (t) :
    tail (a ::ₘ L) t = max 0 (a-t) + tail L t := by simp [tail]

theorem sums_id (ha : A.Presents D) (r : ℤ) : sums r id D = enum (Angular.translate A.γ r) := by
  rw [sums,← ha.1,Order.rows,Multiset.map_map]
  rfl

theorem energy_sums (D : Rows) (r : ℤ) :
    energy (sums r id D) = energy (endpoints D) + 2 * cost D +
      2 * r * (endpoints D).sum + D.card * r^2 := by
  induction D using Multiset.induction_on with
  | empty => simp [endpoints]
  | cons x D ih =>
    rw [sums_cons,energy_cons,ih,ends_cons,energy_cons,energy_cons,cost_cons]
    simp only [angle,id_eq,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem by_energy (he : endpoints D = endpoints S) (h : Precedes D S)
    (hle : energy (sums r id S) ≤ energy (sums r id D)) : D = S := by
  have hn := congrArg Multiset.card he
  simp [endpoints] at hn
  have hc : D.card = S.card := by omega
  rw [energy_sums,energy_sums,he,hc] at hle
  exact h.eq_of_cost he (by omega)

structure Inflation (f : ℤ → ℤ) : Prop where
  strict : StrictMono f
  above : ∀ x, x ≤ f x

theorem id_inflation : Inflation id := ⟨strictMono_id,fun _ ↦ le_rfl⟩

theorem Inflation.gaps (hf : Inflation f) : Monotone (fun x ↦ f x - x) := by
  intro x y h
  obtain ⟨n,hn⟩ : ∃ n : ℕ, y = x + n := ⟨(y-x).toNat,by omega⟩
  rw [hn]
  clear hn h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    have := hf.strict (show x + (n:ℤ) < x+n+1 by omega)
    dsimp only at ih ⊢
    omega

/-- Only the diagonal value and the two indicated convex functions
of weights are used from the compact weight multiplicities. -/
structure Triangular (K : Multiset ℤ → Multiset ℤ → ℂ) (q : ℕ) : Prop where
  highest : ∀ L, L.card = q → K L L = 1
  support : ∀ L E, L.card = q → E.card = q → K L E ≠ 0 →
    (∀ t, tail E t ≤ tail L t) ∧ (E = L ∨ energy E < energy L)

def contribution (K : Multiset ℤ → Multiset ℤ → ℂ) (r : ℤ) (f : ℤ → ℤ) (L : Multiset ℤ)
    (D : Rows) := K L (sums r f D)

section
/-! ## Extracting a nonvanishing compact type by a triangular argument -/

variable {K : Multiset ℤ → Multiset ℤ → ℂ}

def Separating (I : Columns) (r : ℤ) (f : ℤ → ℤ) :=
  ∀ D S, entries I = endpoints D → entries I = endpoints S → sums r f D = sums r f S → D = S

def Character (K : Multiset ℤ → Multiset ℤ → ℂ) (r : ℤ) (f : ℤ → ℤ) (I : Columns)
    (s : Table q) (L : Multiset ℤ) : ℂ := moment (opens 0 I) s (contribution K r f L)

theorem min_tail (h : Support I D) (hs : Layout I s) (v : Rows → ℤ) (e : Rows → ℤ) :
    ∃ S, Support I S ∧ (∀ T, Support I T → v S ≤ v T) ∧
      ∀ T, Support I T → v T ≤ v S → e S ≤ e T := by
  let A := (family s).filter (Support I)
  have hm (T) : T ∈ A ↔ Support I T :=
    ⟨fun ht ↦ (mem_filter.mp ht).2,fun ht ↦ mem_filter.mpr ⟨ht.mem hs,ht⟩⟩
  obtain ⟨Y,hY,hmin⟩ := A.exists_min_image v ⟨D,(hm D).mpr h⟩
  let B := A.filter (fun T ↦ v T ≤ v Y)
  obtain ⟨S,hS,hmin'⟩ := B.exists_min_image e ⟨Y,mem_filter.mpr ⟨hY,le_rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  exact ⟨S,(hm _).mp h₁,fun T ht ↦ h₂.trans (hmin T ((hm _).mpr ht)),
    fun T ht hh ↦ hmin' T (mem_filter.mpr ⟨(hm _).mpr ht,hh.trans h₂⟩)⟩

theorem nonzero_min (hK : Triangular K q) (hi : Signature I q q) (hs : Layout I s)
    (h : Support I D) (hf : Separating I r f) (z : ℤ) :
    ∃ L, L.card = q ∧ Character K r f I s L ≠ 0 ∧ tail L z ≤ tail (sums r f D) z := by
  obtain ⟨S,hS,hmin,hmin'⟩ := min_tail h hs (fun S ↦ tail (sums r f S) z)
    (fun S ↦ energy (sums r f S))
  have hq : (sums r f S).card = q := (sums_card ..).trans (hS.card hi)
  refine ⟨_,hq,?_,hmin D h⟩
  rw [Character,moment_sum,sum_eq_single_of_mem S (hS.mem hs)]
  · rw [contribution,hK.highest _ hq,mul_one]
    exact hs.support.mp hS
  intro T _ ht
  by_cases hT : Support I T
  · rw [contribution]
    apply mul_eq_zero.mpr
    right
    by_contra hn
    obtain ⟨h₁,h₂⟩ := hK.support _ _ hq ((sums_card ..).trans (hT.card hi)) hn
    exact (hmin' T hT (h₁ z)).not_gt (h₂.resolve_left (fun he ↦ ht (hf T S hT.ends hS.ends he)))
  rw [not_iff_not.mpr hs.support,not_not] at hT
  rw [hT,zero_mul]

theorem energy_witness (hK : Triangular K q) (hi : Signature I q q) (hs : Layout I s)
    (hq : D.card = q) (h : Character K r id I s (sums r id D) ≠ 0) :
    ∃ S, Support I S ∧ energy (sums r id S) ≤ energy (sums r id D) := by
  rw [Character,moment_sum] at h
  obtain ⟨S,_,he⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hh,hk⟩ := mul_ne_zero_iff.mp he
  have hS := hs.support.mpr hh
  have ht := hK.support _ _ ((sums_card ..).trans hq) ((sums_card ..).trans (hS.card hi)) hk
  exact ⟨S,hS,ht.2.elim (fun e ↦ le_of_eq (congrArg energy e)) LT.lt.le⟩
end

end Upq.Aq.Pf

end
