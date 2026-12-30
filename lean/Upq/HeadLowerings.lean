import Upq.FirstLowering

/-! # Lowering words from the maximal first coordinate, equation (39) -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}
namespace HeadFace
variable (F : HeadFace L M b)

inductive Word : ℕ → M.V → Prop
  | top (v : L.V) : Word 0 (F.f v)
  | step {d : ℕ} {y : M.V} (h : Word d y) (i : Fin n) : Word (d+1) (M.E i.succ 0 y)

def words := Submodule.span ℂ {y : M.V | ∃ d, F.Word d y}

theorem Word.mem {F : HeadFace L M b} {d} {v} (h : F.Word d v) : v ∈ F.words :=
  Submodule.subset_span ⟨d,h⟩

theorem lowering (i : Fin n) {v} (hv : v ∈ F.words) : M.E i.succ 0 v ∈ F.words := by
  refine map_mem_of_span (M.E i.succ 0) hv ?_
  rintro v ⟨d,hd⟩
  exact Word.mem (Word.step hd i)

theorem word_stable (hm : M.Rational) {d} {v} (hv : F.Word d v)
    (i j : Fin (n+1)) : M.E i j v ∈ F.words := by
  induction hv generalizing i j with
  | top v =>
    induction i using Fin.cases <;> induction j using Fin.cases
    · rw [F.first]
      exact F.words.smul_mem _ (Word.top (F := F) v).mem
    · rw [F.cross]
      exact Submodule.zero_mem _
    · exact F.lowering _ (Word.top (F := F) v).mem
    · rw [F.old]
      exact (Word.top (F := F) _).mem
  | @step d v hv l ih =>
    rw [sub_eq_iff_eq_add.mp (hm.bracket i j l.succ 0 v)]
    apply F.words.add_mem _ (F.lowering l (ih i j))
    apply F.words.sub_mem <;> split
    · exact ih _ _
    · exact F.words.zero_mem
    · exact ih _ _
    · exact F.words.zero_mem

theorem words_top {δ : Weight n} (hl : L.Simple δ) (hm : M.Simple (frontWeight δ b)) :
    F.words = ⊤ := by
  apply hm.irreducible
  · apply Stable.span
    rintro i j v ⟨d,hd⟩
    exact F.word_stable hm.rational hd i j
  obtain ⟨v,_,hv,_⟩ := hl.highest
  refine (Submodule.ne_bot_iff _).mpr ⟨_,(Word.top (F := F) v).mem,?_⟩
  exact fun h ↦ hv (inner_self_eq_zero.mp (by rw [← F.isometry,h,inner_zero_left]))

theorem Word.level {F : HeadFace L M b} {d} {v} (h : F.Word d v) (hm : M.Rational) :
    M.E 0 0 v = ((b:ℂ)-d) • v := by
  induction h with
  | top v => simp [F.first]
  | @step d v hv l ih =>
    rw [sub_eq_iff_eq_add.mp (hm.bracket 0 0 l.succ 0 v),ih,map_smul,
      if_neg (Fin.succ_ne_zero l).symm,if_pos rfl,Nat.cast_succ]
    module

end HeadFace
end Upq.Angular.Space
