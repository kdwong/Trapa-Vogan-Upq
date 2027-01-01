import Upq.Aq.RestoreLabels
import Upq.Aq.OrderedDatum

/-! # The inducing parameters before and after grouping consecutive blocks -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q r s m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {X : Representations.{0} G.pair} {M : ℤ} {L : Multiset ℤ} {A B D U W : Blocks}

namespace Blocks

/-- The ordered factors have identical inducing parameters. Equality of
the blocks after changing the contents retains their row sizes, orientations
and full ordered lists of exponents. The last equality compares the
contents after the respective half-sums have been subtracted. -/
def Restricts (D A B : Blocks) : Prop :=
  ∃ f : ℤ → ℤ, StrictMono f ∧
    A.map (fun b ↦ {b with twiceContent := f b.twiceContent}) = B ∧
    ∀ b ∈ A, f b.twiceContent - B.radical (f b.twiceContent) =
      b.twiceContent - D.radical b.twiceContent

theorem rank_add (A B : Blocks) : rank (A+B) = A.rank + B.rank := by
  simp only [rank,Multiset.map_add,Multiset.sum_add,Nat.cast_add]
  ring

theorem rank_restore (A : Blocks) (t : ℤ) : (A.restore t).rank = A.rank := by
  simp [rank,restore,Multiset.map_map]

theorem radical_add (A B : Blocks) (t : ℤ) :
    radical (A+B) t = A.radical t + B.radical t := by
  simp only [radical,Multiset.filter_add,rank_add]
  ring

theorem radical_restore (A : Blocks) (t u : ℤ) :
    (A.restore u).radical (t+u) = A.radical t := by
  have h₁ : (A.restore u).filter (fun b ↦ b.twiceContent < t+u) =
      restore (A.filter fun b ↦ b.twiceContent < t) u := by
    simp [restore,Multiset.filter_map]
  have h₂ : (A.restore u).filter (fun b ↦ t+u < b.twiceContent) =
      restore (A.filter fun b ↦ t < b.twiceContent) u := by
    simp [restore,Multiset.filter_map]
  rw [radical,h₁,h₂,rank_restore,rank_restore,radical]

theorem earlier.left (h : A.earlier B) {b : UnitaryBlock} (hb : b ∈ A) :
    B.radical b.twiceContent = B.rank := by
  rw [radical,Multiset.filter_eq_self.mpr (h b hb),
    Multiset.filter_eq_nil.mpr (fun a ha ↦ (h b hb a ha).not_gt)]
  simp [rank]

theorem earlier.right (h : A.earlier B) {b : UnitaryBlock} (hb : b ∈ B) :
    A.radical b.twiceContent = -A.rank := by
  rw [radical,Multiset.filter_eq_self.mpr (fun a ha ↦ h a ha b hb),
    Multiset.filter_eq_nil.mpr (fun a ha ↦ (h a ha b hb).not_gt)]
  simp [rank]

theorem restrict_restore {t : ℤ} (he : A.restore t = U)
    (h : ∀ b ∈ U, D.radical b.twiceContent = U.radical b.twiceContent + t) :
    D.Restricts U A := by
  subst U
  refine ⟨fun c ↦ c-t,fun _ _ e ↦ sub_lt_sub_right e t,?_,?_⟩
  · simp [restore,Multiset.map_map]
  intro b hb
  rw [h b hb]
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hb
  dsimp only
  rw [add_sub_cancel_right,radical_restore]
  omega

theorem three_restrictions (ha : A.Valid 0 m) (hd : D.Valid p q) (hb : B.Valid 0 m)
    (hu : A.restore (↑(p+q+m : ℕ)) = U) (hw : B.restore (-(↑(p+q+m : ℕ))) = W)
    (h₁ : U.earlier D) (h₂ : D.earlier W) (h₃ : U.earlier W) :
    (U+D+W).Restricts U A ∧ (U+D+W).Restricts D D ∧ (U+D+W).Restricts W B := by
  have hA : U.rank = m := by rw [← hu,rank_restore]; simp [rank,ha.1,ha.2.1]
  have hB : W.rank = m := by rw [← hw,rank_restore]; simp [rank,hb.1,hb.2.1]
  have hD : D.rank = (p:ℤ) + q := by rw [rank,hd.1,hd.2.1]
  refine ⟨restrict_restore hu ?_,⟨id,strictMono_id,Multiset.map_id _,?_⟩,restrict_restore hw ?_⟩
  · intro b h
    rw [radical_add,radical_add,h₁.left h,h₃.left h,hB,hD]
    omega
  · intro b h
    rw [radical_add,radical_add,h₁.right h,h₂.left h,hA,hB]
    simp
  · intro b h
    rw [radical_add,radical_add,h₃.right h,h₂.right h,hA,hD]
    omega

end Blocks
end Upq.Aq

end
