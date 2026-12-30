import Upq.Aq.Coordinates
import Upq.Aq.OuterSupport
import Mathlib.Data.Fin.Tuple.Sort

/-! # Evaluating a compact row on an ordered list of block constants -/
namespace Upq.Aq.BlockValues
open Finset
variable {J : Columns} {n : ℕ} (f : Column → ℕ) (z : ℕ → ℤ)


def expand (f : Column → ℕ) : Columns → (ℕ → ℤ) → Row
  | [], _ => []
  | c :: J, g => List.replicate (f c) (g 0) ++ expand f J (fun i ↦ g (i+1))

def dot : Row → Row → ℤ
  | a :: x, b :: y => a*b + dot x y
  | _, _ => 0

theorem dot_part (x y : Row) (a : ℤ) (m : ℕ) :
    dot x (List.replicate m a ++ y) = (x.take m).sum*a + dot (x.drop m) y := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    cases x with
    | nil => simp [dot]
    | cons c x =>
      rw [List.replicate_succ,List.cons_append,dot,ih]
      simp [add_mul,add_assoc]

theorem dot_sum (x y : Fin n → ℤ) :
    dot (List.ofFn x) (List.ofFn y) = ∑ i, x i * y i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,dot,ih,Fin.sum_univ_succ]

theorem values (J : Columns) (x y : Row) :
    evaluate (totals J x y) z =
      dot x (expand Column.r J z) + dot y (expand Column.s J z) := by
  induction J generalizing x y z with
  | nil => simp [totals,evaluate,expand,dot]
  | cons c J ih =>
    rw [totals,evaluate,expand,expand,dot_part,dot_part,ih]
    ring

theorem count_ofFn (g : Fin n → ℤ) (a : ℤ) :
    (List.ofFn g).count a = ∑ i, if g i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,ih,Fin.sum_univ_succ]
    simp [add_comm]

theorem counts (J : Columns) (a : ℤ) :
    (expand f J z).count a = ∑ i : Fin J.length, if z i = a then f J[i] else 0 := by
  induction J generalizing z with
  | nil => simp [expand]
  | cons c J ih =>
    rw [expand,List.count_append,List.count_replicate,ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    by_cases he : z 0 = a <;> simp [he]

theorem expand_le (J : Columns) (h : Antitone z) (a : ℤ) (ha : a ∈ expand f J z) :
    a ≤ z 0 := by
  induction J generalizing z with
  | nil => simp [expand] at ha
  | cons c J ih =>
    rw [expand,List.mem_append] at ha
    rcases ha with h₀|h₁
    · exact (List.mem_replicate.mp h₀).2.le
    exact (ih _ (fun _ _ e ↦ h (Nat.succ_le_succ e)) h₁).trans (h (Nat.zero_le _))

theorem decreasing (J : Columns) (h : Antitone z) : (expand f J z).Decreasing := by
  induction J generalizing z with
  | nil => simp [expand,Row.Decreasing]
  | cons c J ih =>
    have h' : Antitone (fun i ↦ z (i+1)) := fun _ _ e ↦ h (Nat.succ_le_succ e)
    rw [expand,Row.Decreasing,List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (.inr le_rfl),ih _ h',?_⟩
    intro a ha b hb
    rw [(List.mem_replicate.mp ha).2]
    exact (expand_le f _ J h' b hb).trans (h (Nat.zero_le _))

end Upq.Aq.BlockValues

/-! # Sorting a row does not change its prescribed multiplicities -/
namespace Upq.Aq.BlockValues
open Finset
variable {J : Columns} {n : ℕ} (f : Column → ℕ) (z : ℕ → ℤ)


theorem ordered (g : Fin n → Fin J.length)
    (hc : ∀ k, (univ.filter fun i ↦ g i = k).card = f J[k]) (hz : Antitone z) :
    expand f J z = List.ofFn fun i ↦ z (g (Tuple.sort g i)) := by
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h h' ↦ le_antisymm h' h)
    (decreasing f z J hz)
  · exact List.pairwise_ofFn.mpr fun _ _ h ↦ hz (Tuple.monotone_sort g h.le)
  apply List.Perm.trans _ ((Tuple.sort g).ofFn_comp_perm (fun i ↦ z (g i))).symm
  apply List.perm_iff_count.mpr
  intro a
  rw [counts,count_ofFn,← sum_fiberwise univ g]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl (fun i hi ↦ show (if z (g i) = a then (1:ℕ) else 0) =
    (if z k = a then 1 else 0) by rw [(mem_filter.mp hi).2]),sum_const,hc]
  split <;> simp

theorem row (g : Fin n → Fin J.length) (hc : ∀ k, (univ.filter fun i ↦ g i = k).card = f J[k])
    (hz : Antitone z) {x : Row} {u : Fin n → ℝ} (hx : Row.Label x u) :
    (∑ i, (u i : ℂ) * (z (g (Tuple.sort g i)) : ℂ)) = (dot x (expand f J z) : ℂ) := by
  obtain ⟨a,rfl,ha⟩ := hx
  rw [ordered _ _ g hc hz,dot_sum]
  simp [ha]

theorem inducing_sum (J : Columns) :
    evaluate (inducing J 0) z =
      ∑ k : Fin J.length, (J[k].size:ℤ) * (exponent J k * z k) := by
  induction J generalizing z with
  | nil => simp [inducing,evaluate]
  | cons c J ih =>
    rw [inducing,evaluate,ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp [exponent,mul_assoc]

end Upq.Aq.BlockValues

/-! # The cone spanned by the adjacent roots of the ordered blocks -/
namespace Upq.Aq
open Multiset

theorem Raised.of_antitone {a b : Row} (hl : a.length = b.length)
    (h : ∀ f : ℕ → ℤ, Antitone f → evaluate a f ≤ evaluate b f) : Raised a b := by
  generalize hx : a.length = n
  induction n generalizing a b with
  | zero =>
    have hy := hl.symm.trans hx
    rw [List.length_eq_zero_iff.mp hx,List.length_eq_zero_iff.mp hy]
    exact ⟨0,by simp,fun _ ↦ by simp⟩
  | succ n ih =>
    cases a with
    | nil => simp at hx
    | cons x a =>
      cases b with
      | nil => simp at hl
      | cons y b =>
        simp only [List.length_cons,Nat.succ.injEq] at hl hx
        have hxy := h (left 1) (antitone_left 1)
        rw [eval_left,eval_left] at hxy
        have hle : x ≤ y := by simpa using hxy
        cases a with
        | nil =>
          have hb : b = [] := List.length_eq_zero_iff.mp hl.symm
          subst b
          have ht := h (fun _ ↦ -1) (fun _ _ _ ↦ le_rfl)
          simp only [evaluate,mul_neg,mul_one,add_zero,neg_le_neg_iff] at ht
          rw [le_antisymm hle ht]
          exact ⟨0,by simp,fun _ ↦ by simp⟩
        | cons z a =>
          have h' (f : ℕ → ℤ) (hf : Antitone f) :
              evaluate ((z - (y-x)) :: a) f ≤ evaluate b f := by
            have he := h (fun i ↦ f i.pred) (fun _ _ e ↦ hf (Nat.pred_le_pred e))
            simp only [evaluate,Nat.pred_zero,Nat.pred_succ] at he ⊢
            linarith
          obtain ⟨R,hR,hf⟩ := ih (a := (z - (y-x)) :: a) hl h' hx
          let t (i : ℕ × ℕ) := (i.1 + 1,i.2 + 1)
          refine ⟨Multiset.replicate (y-x).toNat (0,1) + R.map t,?_,?_⟩
          · intro a ha
            rcases Multiset.mem_add.mp ha with hu|hv
            · rw [(Multiset.mem_replicate.mp hu).2]
              decide
            obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hv
            exact Nat.succ_lt_succ (hR i hi)
          intro f
          rw [evaluate,hf,evaluate,evaluate,evaluate,map_add,sum_add,map_replicate,
            sum_replicate,nsmul_eq_mul,Int.toNat_of_nonneg (sub_nonneg.mpr hle),map_map]
          simp only [t,Function.comp_def]
          ring

end Upq.Aq
