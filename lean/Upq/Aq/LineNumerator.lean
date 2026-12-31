import Upq.Aq.InducingBasis
import Upq.Aq.ShiftedOrder

/-! # Consecutive strings for a one-dimensional inducing representation -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

private theorem at_cell (I : Columns) (k : Fin I.length) (a z : ℤ) (h : z ∈ I[k].entries) :
    (a+k.val,z) ∈ cells a I := by
  induction I generalizing a with
  | nil => exact Fin.elim0 k
  | cons c I ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.cast_zero,add_zero,cells_cons]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨z,h,rfl⟩))
    | succ k =>
      rw [cells_cons,show a + (k.succ.val:ℤ) = a+1+k.val by rw [Fin.val_succ]; omega]
      exact Multiset.mem_add.mpr (.inr (ih k (a+1) h))

variable {d : Layout I p q} (T : d.Numbering)
local notation "n" => (p+q)
local notation "C" => (fun i : Fin n ↦ (Fin.val (Layout.block d (Layout.Numbering.order T i)) : ℤ))
local notation "X" => (T.label ∘ T.order)
local notation "r" => (fun i : Fin n ↦ (n:ℤ) - 1 - Fin.val i)

private theorem line_order : chamber C r r :=
  ⟨fun i j he ↦ Fin.ext (by have h : r i = r j := congrArg Prod.snd he; dsimp only at h; omega),
    fun _ _ _ h ↦ h⟩

theorem line_chamber : chamber C r X := by
  have h (i j) (he : C i = C j) : X i - X j = r i - r j := by
    have hd : d.block (T.order i) = d.block (T.order j) := Fin.ext (Nat.cast_injective (R := ℤ) he)
    have hx := T.label_weight i
    rw [hd] at hx
    have hy := T.label_weight j
    simp only [Function.comp_apply]
    omega
  constructor
  · intro i j he
    have hi : C i = C j := congrArg Prod.fst he
    have hj : X i = X j := congrArg Prod.snd he
    have hu := h i j hi
    rw [hj,sub_self] at hu
    exact (line_order T).1 (Prod.ext hi (sub_eq_zero.mp hu.symm))
  intro i j he hr
  have ht := h i j he
  omega

private theorem line_rank : chamberShift C r = r := by
  funext i
  have he : (univ.filter fun j ↦ C j < C i ∨ C j = C i ∧ r j < r i) = Ioi i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Ioi]
    have han : Antitone C := fun _ _ h ↦ Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp (T.antitone h))
    rcases lt_trichotomy i j with h|rfl|h
    · have := han h.le
      dsimp only at this
      omega
    · simp
    have := han h.le
    dsimp only at this
    omega
  rw [chamberShift,he,Fin.card_Ioi]
  omega

theorem line_cells : enum (fun i ↦ (C i,X i)) = cells 0 I := by
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (EulerOperation.enum_regular.mpr (line_chamber T).1)).mpr ?_) ?_
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_enum.mp hz
    let a := T.order i
    have h : T.label a ∈ I[d.block a].entries := by
      have hi := T.index_lt a
      refine Multiset.mem_map.mpr ⟨I[d.block a].size - 1 - T.index a,
        Multiset.mem_range.mpr (by omega),?_⟩
      unfold Layout.Numbering.label Column.high
      omega
    have hz := at_cell I (d.block a) 0 _ h
    rw [zero_add] at hz
    exact hz
  rw [cells_card,enum_card,Fintype.card_fin,d.rank_total]

theorem ordered_slots {α : Type} [Fintype α] (d : Layout I p q) (c : α → ℤ)
    (hc : enum c = opens 0 I + closes 0 I) :
    ∃ e : α ≃ Fin n, ∀ i, ((d.block (e i)).val:ℤ) = c i := by
  let T := d.numbered
  have ht := congrArg (Multiset.map Prod.fst) (line_cells T)
  rw [enum_map,cells_fst,← hc] at ht
  obtain ⟨e,he⟩ := enum_equiv ht
  exact ⟨e.trans T.order,fun i ↦ (congrFun he i).symm⟩

theorem line_numerator (P : Parabolic G I) (Z : Representations.{0} P.pair)
    (h : P.character Z) :
    ∃ (e : Perm (Fin n)) (c x : Fin n → ℤ), (∀ i, ((P.layout.block (e i)).val:ℤ) = c i) ∧
      enum (fun i ↦ (c i,x i)) = cells 0 I ∧ chamber c x x ∧
      shiftedCharacter P e c x Z = numerator c x := by
  let T := P.layout.numbered
  let c := fun i : Fin n ↦ ((P.layout.block (T.order i)).val:ℤ)
  let x := T.label ∘ T.order
  refine ⟨T.order,c,x,fun _ ↦ rfl,line_cells T,⟨(line_chamber T).1,fun _ _ _ h ↦ h⟩,?_⟩
  have ht : chamberShift c x = r := ((line_order T).shift (line_chamber T)).symm.trans (line_rank T)
  rw [shiftedCharacter,ht,inducing_line P T.order Z h,numerator,numerator,mul_sum]
  apply sum_congr rfl
  intro σ _
  split
  · next he =>
    have ha : P.weight ∘ T.order + r ∘ σ = x ∘ σ := by
      funext i
      have hb : P.layout.block (T.order (σ i)) = P.layout.block (T.order i) :=
        Fin.ext (Nat.cast_injective (R := ℤ) (he i))
      have hi := T.label_weight (σ i)
      rw [hb] at hi
      simp only [Pi.add_apply,Function.comp_apply,Parabolic.weight,x]
      omega
    rw [AddMonoidAlgebra.single_mul_single,one_mul,ha]
  rw [mul_zero]

end Upq.Aq.Pf.WeylTensor
end
