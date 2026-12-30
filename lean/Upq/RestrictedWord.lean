import Upq.RestrictedLabels
import Upq.AngularSides

/-! # The subword of exchanges inside an interval -/

noncomputable section
namespace Upq.Angular
variable {n a b : ℕ} {A : Order n} {B : Order a} {f : Fin a → Fin n}
namespace Order

def Crossing.inside (f : Fin a → Fin n) (c : Crossing n) : Bool :=
  within f c.i && within f c.j

theorem sweep_outside {i : Fin n} (e : within f i = false) :
    (A.sweepAt i).filter (Crossing.inside f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  rcases List.mem_append.mp hc with h|h <;>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;>
    simp [Crossing.inside,outwardAt,inwardAt,e]

theorem Suborder.sweep (h : B.Suborder A f) (i) :
    (A.sweepAt (f i)).filter (Crossing.inside f) =
    (B.sweepAt i).map (Crossing.through f) := by
  have ho : Crossing.inside f ∘ A.outwardAt (f i) = within f := by
    funext j; simp [Crossing.inside,outwardAt,within_true]
  have hi : Crossing.inside f ∘ A.inwardAt (f i) = within f := by
    funext j; simp [Crossing.inside,inwardAt,within_true]
  rw [sweepAt,sweepAt,List.filter_append,List.filter_map,List.filter_map,ho,hi,
    List.filter_reverse,h.laterLabels,← List.map_reverse,List.map_append,
    List.map_map,List.map_map,List.map_map,List.map_map]
  congr 2 <;> funext j <;> simp [Crossing.through,outwardAt,inwardAt,h.radius]

theorem Suborder.word (h : B.Suborder A f) :
    A.word.filter (Crossing.inside f) = B.word.map (Crossing.through f) := by
  let g := fun i ↦ (A.sweepAt i).filter (Crossing.inside f)
  have drop (l : List (Fin n)) : l.flatMap g = (l.filter (within f)).flatMap g := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases e : within f i
      · have he : g i = [] := sweep_outside e
        simp only [List.filter_cons,e,Bool.false_eq_true,if_false,List.flatMap_cons,he,
          List.nil_append,ih]
      · simp only [List.filter_cons,e,if_true,List.flatMap_cons,ih]
  rw [A.radial_word,B.radial_word,List.filter_flatMap,drop A.labels,h.labels,
    List.flatMap_map,List.map_flatMap]
  exact congrArg (fun u ↦ B.labels.flatMap u) (funext h.sweep)

end Order

theorem Sides.L_suborder (S : Sides n a b) (A : Order n) :
    (S.L A).Suborder A S.left :=
  ⟨S.left_anti.injective,S.L_earlier A,S.Lν A⟩
theorem Sides.R_suborder (S : Sides n a b) (A : Order n) :
    (S.R A).Suborder A S.right :=
  ⟨S.right_mono.injective,S.R_earlier A,S.Rν A⟩

end Upq.Angular
