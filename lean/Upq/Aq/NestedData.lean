import Upq.Aq.BlockBottomLayer
import Upq.Aq.SplitRoots

/-! # The two half-sums for nested θ-stable parabolics -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq
open Upq.Aq.Blocks
variable {p q r s : ℕ} {I : Columns} {i : Fin I.length}

theorem Blocks.Bottom.sizes {d : UnitaryBlockDatum p q} {e : UnitaryBlockDatum r s}
    {t : Fin d.length → Fin I.length} (h : Bottom d I t i e)
    (he : e.IsValid) (hr : I[i].r = r) (hs : I[i].s = s) (u : Bool) :
    ∑ k ∈ univ with t k = i, oppositeRow u (d.block k) = oppositeRank u I[i] := by
  obtain ⟨g,hg,hi,hb,_⟩ := h
  rw [Refinement.fibre hg hi]
  have h (k) : oppositeRow u (d.block (g k)) = oppositeRow u (e.block k) := by rw [hb]; rfl
  simp only [h,oppositeRank,hs,hr]
  cases u
  · change (∑ k, ((e.block k).topSize : ℝ)) = (r:ℝ)
    exact_mod_cast Blocks.size_sum e.topBlock _ he.2.2.1
  change (∑ k, ((e.block k).bottomSize : ℝ)) = (s:ℝ)
  exact_mod_cast Blocks.size_sum e.bottomBlock _ he.2.2.2.1

namespace Vogan.Data
variable {D : Data p q} {E : Data r s}
  {t : Fin D.length → Fin I.length} {g : Fin E.length → Fin D.length}

/-- The ordered quasisplit factors with their integral determinant
weights and all the real logarithmic differentials. -/
def factor (D : Data p q) (k : Fin D.length) :=
  (D.r k,D.s k,D.a k,D.b k,List.ofFn (D.t k))

/-- The finer Levi, with its inducing character unchanged, inside
one factor of the larger Levi. -/
def Restriction (D : Data p q) (t : Fin D.length → Fin I.length)
    (i : Fin I.length) (E : Data r s) : Prop :=
  ∃ g : Fin E.length → Fin D.length, StrictMono g ∧
    (∀ k, (∃ j, g j = k) ↔ t k = i) ∧ ∀ k, D.factor (g k) = E.factor k

def outer (I : Columns) (i : Fin I.length) := (detWeight I i : ℝ) / 2

theorem trace_shift (ho : Antitone t) (hs : Sizes D.datum I t)
    (hg : StrictMono g) (hi : ∀ k, (∃ j, g j = k) ↔ t k = i)
    (hb : ∀ j, D.datum.block (g j) = {E.datum.block j with
      twiceContent := (E.datum.block j).twiceContent + detWeight I i}) (k) :
    (D.trace (g k) : ℝ)/2 = (E.trace k : ℝ)/2 + outer I i := by
  have hh (j) : E.datum.block j = {D.datum.block (g j) with
      twiceContent := (E.datum.block j).twiceContent} := by rw [hb]
  have h := Inner.shift ho hs hg hi hh
  rw [← D.radical,← E.radical,outer]
  linarith [twice_radical D.datum (g k),twice_radical E.datum k,
    rowShift_total I i,h true k,h false k]

theorem lambda_shift {j : Fin D.length} {k : Fin E.length}
    (hb : D.datum.block j = {E.datum.block k with
      twiceContent := (E.datum.block k).twiceContent + detWeight I i}) :
    D.lambda j = E.lambda k + outer I i := by
  rw [← D.content,← E.content,hb,UnitaryBlock.content,UnitaryBlock.content,outer]
  simp only [Int.cast_add,add_div]

theorem fine_weights (h : D.Standard) (h' : E.Standard) {j : Fin D.length}
    {k : Fin E.length} (hb : D.datum.block j = {E.datum.block k with
      twiceContent := (E.datum.block k).twiceContent + detWeight I i})
    (ht : (D.trace j : ℝ)/2 = (E.trace k : ℝ)/2 + outer I i) :
    D.a j = E.a k ∧ D.b j = E.b k := by
  have he := lambda_shift hb
  have hd : ((D.a j : ℝ) - D.b j)/2 = ((E.a k : ℝ) - E.b k)/2 := by
    rw [← h.offset,← h'.offset,hb]
    rfl
  simp only [lambda,central,angular,Int.cast_add] at he
  constructor <;> apply Int.cast_injective (α := ℝ) <;> linarith

private def shapeFree (b : UnitaryBlock) :=
  (b.topSize,b.bottomSize,List.ofFn fun j ↦ 2 * b.exponent j)

private theorem shapeFree_eq (D : Data p q) (k) :
    shapeFree (D.datum.block k) = (D.r k,D.s k,List.ofFn (D.t k)) := by
  simp [shapeFree,datum,mul_div_cancel₀]

theorem restriction (h : D.Standard) (h' : E.Standard) (ho : Antitone t)
    (hs : Sizes D.datum I t) (H : Bottom D.datum I t i E.datum) :
    D.Restriction t i E := by
  obtain ⟨g,hg,hi,hb,_⟩ := H
  refine ⟨g,hg,hi,fun k ↦ ?_⟩
  have ⟨ha,hd⟩ := fine_weights h h' (hb k) (trace_shift ho hs hg hi hb k)
  have h₀ : shapeFree (D.datum.block (g k)) = shapeFree (E.datum.block k) := by
    rw [hb]
    rfl
  simpa only [factor,ha,hd,Prod.mk.injEq,true_and] using
    (shapeFree_eq D (g k)).symm.trans (h₀.trans (shapeFree_eq E k))

end Vogan.Data
end Upq.Aq
end
