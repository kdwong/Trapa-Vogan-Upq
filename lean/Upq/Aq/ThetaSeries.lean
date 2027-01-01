import Upq.Aq.ThetaLine

/-! # Equivalence of the two descriptions of the entire induced module -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {d : UnitaryBlockDatum p q} {D : Vogan.Data p q}

/-- Middle-degree induction of the complete Levi principal series,
before taking a subquotient or choosing a lowest type. -/
def FullSeries (G : UnitaryPair p q) (d : UnitaryBlockDatum p q)
    (Y : Representations.{0} G.pair) : Prop :=
  ∃ (B H : Type) (_ : CommRing B) (_ : CommRing H)
    (_ : HopfAlgebra ℂ B) (_ : HopfAlgebra ℂ H)
    (Q : G.coords.BlockInductionCoordinates d B H) (Z : Representations.{0} Q.leviPair),
    Q.IsPrincipalSeries Z ∧ Q.IsCohomologicallyInduced Z Y

theorem inInducedSeries_iff :
    G.coords.InInducedSeries d X ↔
      ∃ Y : Representations.{0} G.pair, FullSeries G d Y ∧ X.IsSubquotient Y := by
  constructor
  · rintro ⟨B,H,hB,hH,b,c,Q,Z,Y,N,i,q,hZ,hY,hi,hq,hi',hq'⟩
    exact ⟨Y,⟨B,H,hB,hH,b,c,Q,Z,hZ,hY⟩,N,ofMap i hi,ofMap q hq,hi',hq'⟩
  rintro ⟨Y,⟨B,H,hB,hH,b,c,Q,Z,hZ,hY⟩,N,i,q,hi,hq⟩
  exact ⟨B,H,hB,hH,b,c,Q,Z,Y,N,linearMap i,linearMap q,hZ,hY,
    morphism_intertwines i,morphism_intertwines q,hi,hq⟩

theorem Vogan.Data.Standard.series_iff (h : D.Standard) :
    D.Series G .positive D.degree Y ↔ FullSeries G D.datum Y := by
  constructor
  · rintro ⟨B,H,hB,hH,b,c,Q,W,M,Z,e,U,N,hw,hm,hz,hu,hn,hy⟩
    exact ⟨B,H,hB,hH,b,c,D.place false true Q,Z,⟨W,M,e,(h.line_iff Q W).mp hw,hm,hz⟩,
      U,N,hu,hn,hy⟩
  rintro ⟨B,H,hB,hH,b,c,Q,Z,⟨W,M,e,hw,hm,hz⟩,U,N,hu,hn,hy⟩
  let R := D.place true false Q
  exact ⟨B,H,hB,hH,b,c,R,W,M,Z,e,U,N,(h.line_iff R W).mpr hw,hm,hz,hu,hn,hy⟩

theorem Vogan.Data.Standard.selects_iff (h : D.Standard) :
    G.coords.InInducedSeries D.datum X ↔
      ∃ Y : Representations.{0} G.pair, D.Series G .positive D.degree Y ∧ X.IsSubquotient Y := by
  simp only [inInducedSeries_iff,h.series_iff]

end Upq.Aq
end
