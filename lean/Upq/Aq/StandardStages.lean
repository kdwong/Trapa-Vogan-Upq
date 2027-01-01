import Upq.Aq.NestedDegree
import Upq.Aq.OuterRange
import Upq.Aq.RestoreTheta

/-! # Induction in stages for the complete standard modules -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq
open Upq.Aq.Blocks
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}
  {D : Vogan.Data p q} {t : Fin D.length → Fin I.length}
  {F : Factors P} {E : F.Parameters} {Y T : F.Modules} {Z W : Representations.{0} P.pair}

/-- Induction in stages before passing to any constituent.
Vogan, Corollary 6.3.10 and equation (6.5.10) on p. 401, with
the product formula for the cohomology of the inner Levi. -/
axiom External.standardStages (ht : P.ThetaStable) (h : D.Standard) (ho : Antitone t)
    (h' : ∀ i, (E i).Standard) (hr : ∀ i, D.Restriction t i (E i))
    (hd : D.degree = P.N.degree + ∑ i, (E i).degree)
    (hy : ∀ i, (E i).Series (F.K i) .negative (E i).degree (Y i)) :
    ∃ (W : Representations.{0} P.pair) (A : Representations.{0} G.pair),
      F.Product Y W ∧ D.Series G .negative D.degree A ∧ Nonempty (P.induce.obj W ≅ A)

namespace Blocks.Factors

theorem good_product (h' : ∀ i, (E i).Standard)
    (hb : ∀ i, Bottom D.datum I t i (E i).datum)
    (hg : ∀ j k, t j < t k → ∀ x ∈ (D.datum.block j).signedCoordinateList,
      ∀ y ∈ (D.datum.block k).signedCoordinateList, y < x)
    (hy : ∀ i, (E i).Series (F.K i) .negative (E i).degree (Y i))
    (hw : F.Product Y W) : F.WeaklyGood W := by
  choose f hf using fun i ↦ (h' i).negative_character (hy i)
  exact ⟨hw.finite (tensor_length fun i ↦ (h' i).finite_series (hy i)),
    fun i ↦ (E i).gamma ∘ f i,hw.character hf,
    fun i j hij a b ↦ (positive hb hg f i j hij a b).le⟩

/-- A common constituent of the complete and selected inductions,
with the ambient lowest type. The two changes of chamber take place
on opposite sides of the argument. -/
theorem select (ht : P.ThetaStable) (hi : Z.IsIrreducible) (h : D.Standard)
    (ho : Antitone t) (h' : ∀ i, (E i).Standard)
    (hb : ∀ i, Bottom D.datum I t i (E i).datum)
    (hg : ∀ j k, t j < t k → ∀ x ∈ (D.datum.block j).signedCoordinateList,
      ∀ y ∈ (D.datum.block k).signedCoordinateList, y < x)
    (hT : F.Full T Z) (hc : ∀ i, (T i).IsHarishChandra)
    (hir : ∀ i, (T i).IsIrreducible)
    {ξ : F.Types} (hξ : ∀ i, (ξ i).val = (E i).weight)
    (hocc : ∀ i, (F.K i).Occurs (T i) (ξ i))
    (hs : ∀ i, (F.K i).coords.InInducedSeries (E i).datum (T i)) :
    ∃ V : Pf.SimpleObject G, Designated D.datum G V.val ∧ V.val.IsSubquotient (P.induce.obj Z) := by
  choose Y hy hq using fun i ↦ Vogan.Data.change (h' i) (hc i) (hir i) (hξ i) (hocc i)
    ((h' i).selects_iff.mp (hs i)) .negative
  have hr := restricted h ho h' hb
  obtain ⟨W,A,hw,ha,⟨e⟩⟩ := External.standardStages ht h ho h' hr
    (Vogan.Data.degree_add h ho h' hr) hy
  obtain ⟨B,hB⟩ := h.finite_series ha
  have hz := subquotient hi hT hw hq
  let μ : Dominant p q := ⟨D.datum.lowestWeight,h.valid.2.2.2.2.2.2⟩
  have hμ : μ.val = D.weight := h.weight_eq
  have hshift := shifted h ho hμ h' hξ hb
  obtain ⟨V,hv,hz',hv'⟩ := induce_type ht (good_product h' hb hg hy hw) hi hz
    (hT.highest hi.1 hc hir hocc) hshift (hB.of_iso e)
  have hu := subquotient_of_iso e hv'
  have hl := h.lowest ha hu hμ hv
  exact ⟨V,⟨h.valid,hl,h.selects_iff.mpr (Vogan.Data.change h V.property.1 V.property.2
    hμ hv ⟨A,ha,hu⟩ .positive)⟩,hz'⟩

end Blocks.Factors
end Upq.Aq
end
