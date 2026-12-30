import Upq.MixedStep
import Upq.MixedConclusion

/-! # Section 18. Proof by least length

Every premise of the theorem below is an explicit intermediate result
to be proved for the compact opposition form. -/

namespace Upq.Angular.SignPredicates
variable {S : SignPredicates}

/-- Combine the compact-form results of Sections 5–17. The only
equal-angle assertion used is the necessity of (51). -/
theorem criterion_of_conflict
    (zero : S.Vacuous) (tests : S.PositiveTests) (restrictP : S.RestrictP)
    (faces : S.Faces) (af : S.AuxiliaryFace) (dualP : S.DualPositive) (dualT : S.DualTests)
    (poles : S.Poles) (bound : S.UpperBound) (upper : S.UpperPoint)
    (move : S.Move) (del : S.DeleteExtreme) (ins : S.Insert) (first : S.FirstInsert)
    (outside : S.Outside) (equal : S.EqualCounts) (delete : S.DeleteTests)
    (remove : S.RemovePortion) (restore : S.RestoreTests)
    (below : S.BelowPoint) (low : S.LowerPoint) (lower : S.LowerCounts)
    (last : S.LastRow)
    (conflict : ∀ {m g : ℕ} {D R : Rows} {y : Row} {a b : ℤ},
      S.Obstruction m D y a b → Selection D a b g R → S.Remaining R (a+g) y.u → False) : S.Criterion := by
  apply S.of_least
  intro L small counter
  have leading : S.DeleteLeading L.card :=
    fun hs hp hx ↦ small.delete_leading del ins first tests restrictP below hs hp hx
  have top : S.RemoveCounter L.card :=
    fun hs hf hx ↦ remove_counter delete ins first faces outside leading small hs hf hx
  have large : S.LargeRadius L.card := large_radius small leading tests ins first below outside remove low upper
  obtain ⟨_,_,_,ends⟩ := two_ends zero tests faces equal lower top large rfl counter
  obtain ⟨x,y,D,z,h,hz,ho⟩ := ends.orient dualP dualT
  obtain ⟨X,Y,hd,hx,hy⟩ := h.extend dualP dualT top first move
  rw [← hx,← hy] at ho
  obtain ⟨b,obs⟩ := hd.mixed hz ho small top large dualP del ins tests faces af equal lower last
  obtain ⟨g,R,sel⟩ := select_portion faces af equal lower obs
  have rem := after_deletion faces af poles bound remove restore ins first dualP del small obs sel
  exact conflict obs sel rem

/-- The alternative conclusion using the exterior shift and partial trace. -/
theorem criterion_of_sections
    (zero : S.Vacuous) (tests : S.PositiveTests) (restrictP : S.RestrictP)
    (faces : S.Faces) (af : S.AuxiliaryFace) (dualP : S.DualPositive) (dualT : S.DualTests)
    (poles : S.Poles) (bound : S.UpperBound) (upper : S.UpperPoint)
    (move : S.Move) (del : S.DeleteExtreme) (ins : S.Insert) (first : S.FirstInsert)
    (outside : S.Outside) (equal : S.EqualCounts) (delete : S.DeleteTests)
    (remove : S.RemovePortion) (restore : S.RestoreTests)
    (below : S.BelowPoint) (low : S.LowerPoint) (lower : S.LowerCounts)
    (last : S.LastRow) (shift : S.ShiftPositive) (exhausted : S.Exhausted)
    (change : S.ShiftDual) (ext : S.ExteriorBound) (trace : S.PartialTrace)
    (reinsert : S.Reinsert) : S.Criterion :=
  criterion_of_conflict zero tests restrictP faces af dualP dualT poles bound upper
    move del ins first outside equal delete remove restore below low lower last
    (fun h sel hr ↦ mixed_contradiction shift exhausted change ext trace reinsert h sel hr)

end Upq.Angular.SignPredicates
