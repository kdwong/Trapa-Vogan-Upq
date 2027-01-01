import Upq.Aq.SeriesLowest
import Upq.Aq.ThetaCenter

/-! # Infinitesimal character and lowest types of a standard module -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq
variable {p q : ℕ} {G : UnitaryPair p q} {Y : Representations.{0} G.pair}
  {D : Vogan.Data p q}

/-- Vogan, Theorem 6.5.9(a), in the subrepresentation convention. -/
theorem Vogan.Data.Standard.negative_character (h : D.Standard) (hy : D.Series G .negative D.degree Y) :
    ∃ e : Fin (p+q) ≃ D.Index, G.coords.HasMatrixInfinitesimalCharacter Y
      (fun i ↦ D.lambda (e i).1 - D.radial (e i)) := by
  obtain ⟨e,he⟩ := h.series_character hy
  refine ⟨e,?_⟩
  simp only [sub_eq_add_neg]
  exact he

theorem Vogan.Data.Standard.finite_series (h : D.Standard) {c : Vogan.Chamber}
    (hy : D.Series G c D.degree Y) : ∃ A, Pf.Series G Y A := by
  obtain ⟨B,H,hB,hH,u,v,R,hY⟩ := hy
  obtain ⟨Z,hz,⟨e⟩⟩ := Vogan.Data.to_functor R hY
  obtain ⟨_,_,_,hZ,_⟩ := External.principalComparison R h hz c
  choose W hW using Vogan.Data.euler R
  obtain ⟨_,_,_,hA,_⟩ := hZ.euler (BlockInduction.normalized R) W hW
  exact ⟨_,(hA D.degree).of_iso e⟩

end Upq.Aq
end
