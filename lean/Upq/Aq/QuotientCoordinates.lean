import Upq.Aq.CompactDeterminant
import Upq.Aq.RowFactors
import Upq.Aq.Concentration

/-! # Directed off-block entries of the upper compact quotient -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Relative.Wedge
open ClassicalFPP.LieCochain
variable {j : ℕ}

def pair : Root p m → Node p m × Node p m
  | .inl a => ends a
  | .inr a => (ends a).swap

theorem diff (a : Root p m) :
    height (pair a).1 - height (pair a).2 = signed a := by
  cases a with
  | inl a => rfl
  | inr a => simp [pair,signed,grade]

theorem ends_lt (a : Pos p m) : height (ends a).2 < height (ends a).1 :=
  sub_pos.mp (grade_pos _)

theorem distinct (a : Root p m) : height (pair a).1 ≠ height (pair a).2 := by
  cases a with
  | inl a => exact (ends_lt a).ne'
  | inr a => exact (ends_lt a).ne

theorem pair_injective : Function.Injective (pair (p := p) (m := m)) := by
  have ne (a b : Pos p m) (h : ends a = (ends b).swap) : False := by
    have e := ends_lt a
    rw [h] at e
    exact lt_asymm (ends_lt b) e
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (injective h)
  · exact (ne a b h).elim
  · exact (ne b a h.symm).elim
  · exact congrArg Sum.inr (injective (Prod.swap_injective h))

theorem covers (i j : Node p m) (h : height i ≠ height j) :
    ∃ a : Root p m, pair a = (i,j) := by
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · exact (h rfl).elim
  · exact ⟨.inl (.inl (.inl (i,j))),rfl⟩
  · exact ⟨.inl (.inr (i,j)),rfl⟩
  · exact ⟨.inr (.inl (.inl (j,i))),rfl⟩
  · exact (h rfl).elim
  · exact ⟨.inl (.inl (.inr (i,j))),rfl⟩
  · exact ⟨.inr (.inr (j,i)),rfl⟩
  · exact ⟨.inr (.inl (.inr (j,i))),rfl⟩
  · exact (h rfl).elim

/-! ## The two opposite systems of compact roots have contragredient actions -/

def blocks (X : Mat p m) := ∀ i j, height i ≠ height j → X i j = 0

def bracketEntry (X : Mat p m) (a b : Root p m) : ℂ :=
  (if (pair a).2 = (pair b).2 then X (pair b).1 (pair a).1 else 0) -
  (if (pair a).1 = (pair b).1 then X (pair a).2 (pair b).2 else 0)

theorem crossed {X : Mat p m} (h : blocks X) (a b : Root p m)
    (hd : signed a ≠ signed b) : bracketEntry X a b = 0 := by
  have he := fun (h₁ : height (pair b).1 = height (pair a).1)
      (h₂ : height (pair a).2 = height (pair b).2) ↦
    hd (by rw [← diff,← diff,h₁,h₂])
  have h₁ (e : (pair a).2 = (pair b).2) : X (pair b).1 (pair a).1 = 0 :=
    h _ _ fun w ↦ he w (congrArg height e)
  have h₂ (e : (pair a).1 = (pair b).1) : X (pair a).2 (pair b).2 = 0 :=
    h _ _ fun w ↦ he (congrArg height e.symm) w
  unfold bracketEntry
  split_ifs with hx hy <;> simp_all only [sub_self]

theorem formula {X : Mat p m} (h : blocks X) (a b : Root p m) :
    action X (Pi.single a 1) b = bracketEntry X a b := by
  rw [action,Matrix.toLin'_apply,Matrix.mulVec_single]
  simp only [MulOpposite.op_one,one_smul,Matrix.col_apply]
  have sep (i j : Pos p m) : signed (Sum.inl i) ≠ signed (Sum.inr j) :=
    ne_of_gt (lt_trans (neg_neg_of_pos (grade_pos j)) (grade_pos i))
  rcases a with a|a <;> rcases b with b|b
  · rfl
  · exact (crossed h _ _ (sep a b)).symm
  · exact (crossed h _ _ (sep b a).symm).symm
  simp only [Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.transpose_apply,
    positive,Matrix.of_apply,bracketEntry,pair,Prod.fst_swap,Prod.snd_swap,neg_sub]
  simp only [eq_comm]
  rfl

end Relative.Wedge

section
open CategoryTheory
namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {s : Middle e hn hm P.layout} (r : Sorting s)
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}
namespace Sorting
local notation "𝔨" => Rows.compactLie H
local notation "𝔩" => P.compactLevi
local notation "𝕋" => (𝔨) ⧸ P.compactLevi.toSubmodule
local notation "𝓝" => Node p m

/-! ## Ordered coordinates on the compact quotient -/

abbrev idx (i : 𝓝) := first q (r.order i)

theorem idx_inj : Function.Injective r.idx :=
  fun _ _ h ↦ r.order.injective (Sum.inl.inj (finSumFinEquiv.injective h))

theorem heights (i : 𝓝) :
    height i = 1 - ((P.layout.block (r.idx i)).val : ℤ) := by
  rcases i with i | (i | i)
  · rw [idx,r.left]; rfl
  · rw [idx,r.middle]; rfl
  · rw [idx,r.right]; rfl

theorem eq_block (i j : 𝓝) :
    P.layout.block (r.idx i) = P.layout.block (r.idx j) ↔ height i = height j := by
  rw [r.heights,r.heights,sub_right_inj,Nat.cast_inj,Fin.ext_iff]

def mat : (𝔨) →ₗ[ℂ] Mat p m where
  toFun x := (H.coords.lie x.val).submatrix r.idx r.idx
  map_add' x y := congrArg (fun A ↦ Matrix.submatrix A r.idx r.idx)
    (map_add H.coords.lie x.val y.val)
  map_smul' c x := congrArg (fun A ↦ Matrix.submatrix A r.idx r.idx)
    (map_smul H.coords.lie c x.val)

theorem blocks (x : 𝔩) : Wedge.blocks (r.mat x.val) := by
  intro i j h
  have hx := (P.mem_compactLevi _).mp x.property
  rw [P.levi_entries] at hx
  exact hx _ _ (fun e ↦ h ((r.eq_block i j).mp e))

def single (a : Root p m) : 𝔨 :=
  Invariant.generator H (r.order (Wedge.pair a).1) (r.order (Wedge.pair a).2)

theorem single_matrix (a : Root p m) :
    H.coords.lie (r.single a).val = Matrix.single (r.idx (Wedge.pair a).1)
      (r.idx (Wedge.pair a).2) 1 := RowProjection.matrix _ _

def entries : (𝔨) →ₗ[ℂ] Tangent p m :=
  LinearMap.pi fun a ↦ (Matrix.entryLinearMap ℂ ℂ (Wedge.pair a).1 (Wedge.pair a).2).comp r.mat

theorem entries_single (a : Root p m) : r.entries (r.single a) = Pi.single a 1 := by
  funext b
  change H.coords.lie (r.single a).val (r.idx (Wedge.pair b).1) (r.idx (Wedge.pair b).2) = _
  rw [r.single_matrix,Matrix.single_apply,Pi.single_apply]
  by_cases h : a = b
  · subst b; simp
  rw [if_neg,if_neg (Ne.symm h)]
  exact fun k ↦ h (Wedge.pair_injective (Prod.ext (r.idx_inj k.1) (r.idx_inj k.2)))

/-! ## Kernel and image of the off-block coordinate map -/

theorem entries_kernel : LinearMap.ker r.entries = P.compactLevi.toSubmodule := by
  apply Submodule.ext
  intro x
  change r.entries x = 0 ↔ x ∈ P.compactLevi
  rw [P.mem_compactLevi,P.levi_entries]
  constructor
  · intro h i j hij
    by_cases he : i.val < p+2*m ↔ j.val < p+2*m
    · by_cases hi : i.val < p+2*m
      · have hj := he.mp hi
        obtain ⟨a,rfl⟩ := (first_range (q := q)).mpr hi
        obtain ⟨b,rfl⟩ := (first_range (q := q)).mpr hj
        obtain ⟨a,rfl⟩ := r.order.surjective a
        obtain ⟨b,rfl⟩ := r.order.surjective b
        obtain ⟨u,hu⟩ := covers a b (fun e ↦ hij ((r.eq_block a b).mpr e))
        have hz : r.mat x (Wedge.pair u).1 (Wedge.pair u).2 = 0 := congrFun h u
        rw [hu] at hz
        exact hz
      exact (hij (r.one_block i j (le_of_not_gt hi) (le_of_not_gt (hi ∘ he.mpr)))).elim
    exact (Rows.compact_iff H x.val).mp x.property _ _ he
  · intro h
    funext a
    exact h _ _ (fun k ↦ distinct a ((r.eq_block _ _).mp k))

theorem entries_onto : Function.Surjective r.entries := by
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff,← (base p m).span_eq,Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  exact ⟨r.single a,(r.entries_single a).trans (Pi.basisFun_apply _ _ _).symm⟩

def coordinates : (𝕋) ≃ₗ[ℂ] Tangent p m :=
  (Submodule.quotEquivOfEq _ _ r.entries_kernel.symm).trans
    (r.entries.quotKerEquivOfSurjective r.entries_onto)

theorem coordinate_mk (x : 𝔨) :
    r.coordinates (P.compactLevi.toSubmodule.mkQ x) = r.entries x := rfl

end Sorting
end Relative
end

end Upq.Aq

end
