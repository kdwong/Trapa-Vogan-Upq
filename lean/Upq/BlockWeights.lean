import Upq.JointFace
import Upq.CompactRoots

/-! # The total weight of a simple factor and lowering words between two intervals -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular
variable {n a b : ℕ}

theorem box_sum (i : Fin a) : ∑ j, box i j = 1 := by simp [box]
theorem shift_sum (α : Weight a) (i j : Fin a) :
    ∑ k, (α + box i - box j) k = ∑ k, α k := by
  simp only [Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,box_sum,add_sub_cancel_right]

/-- The span of weight vectors with the prescribed total weight is stable
under all matrix units. -/
theorem Space.Simple.fixed_sum {L : Space a} {δ : Weight a} (hl : L.Simple δ) (u : L.V) :
    u ∈ Submodule.span ℂ {v | ∃ α : Weight a, v ∈ L.weight α ∧ ∑ i, α i = ∑ i, δ i} := by
  let P := Submodule.span ℂ {v | ∃ α : Weight a, v ∈ L.weight α ∧ ∑ i, α i = ∑ i, δ i}
  have hs : L.Stable P := by
    apply Space.Stable.span
    rintro i j v ⟨α,hα,he⟩
    exact Submodule.subset_span ⟨_,hl.rational.shift i j hα,(shift_sum α i j).trans he⟩
  obtain ⟨w,hw,h₀,_⟩ := hl.highest
  exact hl.mem_stable hs h₀ (Submodule.subset_span ⟨δ,hw,rfl⟩) u

namespace JointFace
variable {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} (F : JointFace S L N M c) (t : ℤ)

/-- The two weights record the negative of the left diagonal and the right
diagonal. A lowering between intervals adds one box to each. -/
inductive Word : Weight a → Weight b → M.V → Prop
  | top {α β} {u : L.V} {v : N.V} (hu : u ∈ L.weight α) (hv : v ∈ N.weight β)
      (ht : ∑ i, α i = t) : Word α β (F.f u v)
  | step {α β w} (h : Word α β w) (i : Fin a) (k : Fin b) :
      Word (α + box i) (β + box k) (M.E (S.r k) (S.l i) w)

def words := Submodule.span ℂ {w : M.V | ∃ α β, F.Word t α β w}

theorem Word.mem {F : JointFace S L N M c} {t α β w} (h : F.Word t α β w) :
    w ∈ F.words t := Submodule.subset_span ⟨α,β,h⟩

theorem Word.bound {F : JointFace S L N M c} {t α β w} (h : F.Word t α β w) :
    t ≤ ∑ i, α i := by
  induction h with
  | top _ _ ht => exact ht.ge
  | step h i k ih =>
    simp only [Pi.add_apply,sum_add_distrib,box_sum]
    omega

theorem words_contain {δ : Weight a} (hl : L.Simple δ) (hn : N.Rational)
    (u : L.V) (v : N.V) : F.f u v ∈ F.words (∑ i, δ i) := by
  refine map_mem_of_span (F.f.flip v) (hl.fixed_sum u) ?_
  rintro u ⟨α,hα,he⟩
  refine map_mem_of_span (F.f u) (hn.integral v) ?_
  rintro v ⟨β,hβ⟩
  exact Word.mem (Word.top hα hβ he)

end JointFace
end Upq.Angular
