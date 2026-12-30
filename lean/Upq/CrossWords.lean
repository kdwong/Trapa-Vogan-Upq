import Upq.BlockWeights
import Upq.OmitAt

/-! # Generation of the old simple copy by lowerings between the two intervals -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.JointFace
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c) {t : ℤ}

theorem words_lower (i k) {w} (h : w ∈ F.words t) :
    M.E (S.r k) (S.l i) w ∈ F.words t := by
  refine map_mem_of_span (M.E (S.r k) (S.l i)) h ?_
  rintro w ⟨α,β,hw⟩
  exact Word.mem (Word.step hw i k)

theorem word_stable (hm : M.Rational) (hl : L.Rational) (hn : N.Rational)
    {α β w} (h : F.Word t α β w) (i j : Fin n) :
    (M.omitAt S.mark).E i j w ∈ F.words t := by
  induction h generalizing i j with
  | @top α β u v hu hv he =>
    change M.E (S.mark.succAbove i) (S.mark.succAbove j) (F.f u v) ∈ _
    rcases S.cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases S.cases j with ⟨j,rfl⟩|⟨j,rfl⟩
    · change M.E (S.l i) (S.l j) (F.f u v) ∈ _
      rw [F.left]
      exact Submodule.neg_mem _ (Word.mem (Word.top (hl.shift j i hu) hv
        ((shift_sum α j i).trans he)))
    · change M.E (S.l i) (S.r j) (F.f u v) ∈ _
      rw [Sides.face_cross hm (F.mem u v)]
      exact Submodule.zero_mem _
    · exact F.words_lower j i (Word.mem (Word.top hu hv he))
    · change M.E (S.r i) (S.r j) (F.f u v) ∈ _
      rw [F.right]
      exact Word.mem (Word.top hu (hn.shift i j hv) he)
  | @step α β w h u v ih =>
    change (M.omitAt S.mark).E i j ((M.omitAt S.mark).E (S.right v) (S.left u) w) ∈ _
    rw [sub_eq_iff_eq_add.mp ((hm.omitAt S.mark).bracket i j _ _ w)]
    apply Submodule.add_mem _ _ (F.words_lower u v (ih i j))
    apply Submodule.sub_mem <;> split
    · exact ih _ _
    · exact Submodule.zero_mem _
    · exact ih _ _
    · exact Submodule.zero_mem _

theorem words_stable (hm : M.Rational) (hl : L.Rational) (hn : N.Rational) (t : ℤ) :
    (M.omitAt S.mark).Stable (F.words t) := by
  apply Space.Stable.span
  rintro i j w ⟨α,β,h⟩
  exact F.word_stable hm hl hn h i j

theorem contains_copy {δ : Weight a} {η : Weight n} {U : Space n}
    (hm : M.Rational) (hl : L.Simple δ) (hn : N.Rational) (hu : U.Simple η)
    (e : U.Embedding (M.omitAt S.mark)) {u v z} (h : e.f z = F.f u v) (hz : z ≠ 0)
    (y : U.V) : e.f y ∈ F.words (∑ i, δ i) := by
  refine hu.stable_image e.f e.equiv (F.words_stable hm hl.rational hn _) hz ?_ y
  rw [h]
  exact F.words_contain hl hn u v

end Upq.Angular.JointFace
