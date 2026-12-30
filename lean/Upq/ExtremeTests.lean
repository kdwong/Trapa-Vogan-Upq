import Upq.DirectImage
import Upq.SecondOpposition
import Upq.OrthogonalOpposition

/-! # Proposition 10.2. Deleting the marked row

A highest vector for the enlarged simple module generates both the original
simple module and the highest face for the two intervals. The former has its
required weight space in the direct image of the latter. -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular
variable {n a b : ℕ} {S : Sides n a b} {A : Order n} {x : Row}
    {D R : Rows} {i : Fin a} {k : Fin b} {m : Fin (n+1)}
    {U : Space n} {L : Space a} {N : Space b} {M : Space (n+1)}

theorem Sides.common_highest (hu : U.Simple (S.old A i k))
    (hl : L.Simple ((S.L A).γ - box i)) (hn : N.Simple ((S.R A).γ - box k))
    (hm : M.Simple (S.raised A x m i k)) :
    ∃ (e : U.Embedding (M.omitAt S.mark)) (F : JointFace S L N M x.γ),
      ∃ z u v, z ≠ 0 ∧ e.f z = F.f u v := by
  obtain ⟨w,hw,hw₀,hk⟩ := hm.highest
  have ho : w ∈ (M.omitAt S.mark).weight (S.old A i k) := by
    intro j
    simpa only [Sides.raised_old] using hw (S.mark.succAbove j)
  obtain ⟨e,z,hz⟩ := Space.External.highestCopy hu (hm.rational.omitAt S.mark) ho hw₀
    (fun p q hpq ↦ hk _ _ (Fin.succAbove_lt_succAbove_iff.mpr hpq))
  have hf : w ∈ S.face M x.γ :=
    ⟨by rw [hw,Sides.raised_mark],fun j ↦ hk _ _ (S.l_lt j),fun j ↦ hk _ _ (S.lt_r j)⟩
  have h₁ : w ∈ (M.transposed S.l).weight ((S.L A).γ - box i) := by
    intro j
    change -M.E (S.mark.succAbove (S.left j)) (S.mark.succAbove (S.left j)) w = _
    rw [hw,Sides.raised_old,Sides.old_left,Int.cast_neg,neg_smul,neg_neg]
  have h₂ : w ∈ (M.subrank S.r).weight ((S.R A).γ - box k) := by
    intro j
    change M.E (S.mark.succAbove (S.right j)) (S.mark.succAbove (S.right j)) w = _
    rw [hw,Sides.raised_old,Sides.old_right]
  obtain ⟨F,u,v,he⟩ := JointFace.of_highest hl hn hm.rational hw₀ hf h₁ h₂ hk
  exact ⟨e,F,z,u,v,fun hz₀ ↦ hw₀ (by rw [← hz,hz₀,map_zero]),hz.trans he.symm⟩

namespace Opposition

theorem crossing_nonnegative (h : LowerCut A x D R) (hc : A.CutAt x.γ S.mark)
    (hb : (A.adjoinAt x S.mark m).Presents (x ::ₘ (D+R))) (hu : U.Simple (S.old A i k))
    (hl : L.Simple ((S.L A).γ - box i)) (hn : N.Simple ((S.R A).γ - box k))
    (hm : M.Simple (S.raised A x m i k)) : A.Nonnegative U := by
  obtain ⟨e,F,z,u,v,hz,he⟩ := Sides.common_highest hu hl hn hm
  intro y hy
  have ht : ∑ j, (S.L A).γ j = (∑ j, ((S.L A).γ - box i) j) + 1 := by
    simp only [Pi.sub_apply,sum_sub_distrib,box_sum,sub_add_cancel]
  obtain ⟨p,hp⟩ := F.direct_preimage hm.rational ht (e.weight hy)
    (F.contains_copy hm.rational hl hn.rational hu e he hz y)
  have hp' := F.lower_nonnegative h hc hb hu.dominant hl hn hm p
  rw [hp,e.opposition hu.rational (hm.rational.omitAt S.mark),e.isometry] at hp'
  exact hp'

theorem crossing_test (h : LowerCut A x D R) {p q : Fin n}
    (hp : x.γ ≤ A.γ p) (hq : A.γ q < x.γ) (hu : U.Simple (A.γ + box p - box q)) :
    A.Nonnegative U := by
  obtain ⟨j,hj⟩ := Order.cut_exists h.present.2.1 x.γ
  obtain ⟨a,b,S,rfl⟩ := Sides.exists_at j
  rcases S.cases p with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases S.cases q with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact (hq.not_ge (Sides.left_angle hj k)).elim
    · change U.Simple (S.old A i k) at hu
      obtain ⟨m,hb⟩ := hj.insert h.present
      obtain ⟨L,hl⟩ := Space.External.simple (Sides.left_sub hu.dominant).1
      obtain ⟨N,hn⟩ := Space.External.simple (Sides.right_sub hu.dominant).1
      obtain ⟨M,hm⟩ := Space.External.simple (Sides.first hj hu.dominant m).1
      exact crossing_nonnegative h hj hb hu hl hn hm
  · exact ((Sides.right_angle hj i).not_ge hp).elim

/-- Proposition 10.2. All first tests survive deletion of the extreme row. -/
theorem delete_tests : oneSigns.DeleteTests := by
  apply deletion_reduction
  intro n A x D R h i j _ hp hq U hu
  exact crossing_test h hp hq hu

end Opposition
end Upq.Angular
