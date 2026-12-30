import Upq.Shapes

/-! # Finiteness of the four partitions at the first changes -/

noncomputable section
open ClassicalFPP
namespace Upq.Shape

variable {p q r s : ℕ}

theorem ext_entries {Q R : Shape p q} (h : ∀ i, entry Q.pos.val i = entry R.pos.val i)
    (g : ∀ i, entry Q.neg.val i = entry R.neg.val i) : Q = R := by
  have he : Q.pos = R.pos := Subtype.ext (entry_injective (funext h))
  have hf : Q.neg = R.neg := Subtype.ext (entry_injective (funext g))
  cases Q
  cases R
  simp_all

theorem target_injective (hr : p+q ≤ r) (hs : p+q ≤ s) :
    Function.Injective (fun Q : Shape p q ↦ Q.target r s) := by
  intro Q R h
  change Q.target r s = R.target r s at h
  apply ext_entries
  · intro i
    rw [← Q.target_pos hr hs, ← R.target_pos hr hs, h]
  · intro i
    rw [← Q.target_neg hr hs, ← R.target_neg hr hs, h]

def neighbors (Q : Shape p q) : Set (Shape p q) :=
  {R | ∃ r s, p+q ≤ r ∧ p+q ≤ s ∧ First (Q.target r s).val (R.target r s).val}

theorem finite_neighbors (Q : Shape p q) : Q.neighbors.Finite := by
  let U : Set (Index p q → ℝ) := {x | ∀ i, x i ∈ ({-1,0,1} : Set ℝ)}
  have hu : U.Finite := Set.Finite.pi' (fun _ ↦ by simp)
  let f := fun R : Shape p q ↦
    ((fun i ↦ entry R.pos.val i - entry Q.pos.val i),
      fun i ↦ entry R.neg.val i - entry Q.neg.val i)
  have hi : Function.Injective f := by
    intro R T h
    exact ext_entries (fun i ↦ sub_left_inj.mp (congrFun (congrArg Prod.fst h) i))
      (fun i ↦ sub_left_inj.mp (congrFun (congrArg Prod.snd h) i))
  refine Set.Finite.of_injOn (f := f) ?_ hi.injOn (hu.prod hu)
  rintro R ⟨r,s,hr,hs,h⟩
  obtain ⟨a,b,_,he⟩ := h.as_transfer
  have hdiff (k : Index r s) :
      entry (R.target r s).val k - entry (Q.target r s).val k ∈ ({-1,0,1} : Set ℝ) := by
    rw [he, entry_transfer]
    split_ifs <;> simp
  constructor
  · intro i
    change entry R.pos.val i - entry Q.pos.val i ∈ _
    rw [← R.target_pos hr hs, ← Q.target_pos hr hs, sub_sub_sub_cancel_right]
    exact hdiff _
  · intro i
    change entry R.neg.val i - entry Q.neg.val i ∈ _
    rw [← R.target_neg hr hs, ← Q.target_neg hr hs, sub_sub_sub_cancel_right]
    exact hdiff _

end Upq.Shape
