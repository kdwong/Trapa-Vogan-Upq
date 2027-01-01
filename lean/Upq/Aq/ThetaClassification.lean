import Upq.Aq.ThetaSpectrum
import Upq.Aq.FineRestriction
import Upq.Aq.StandardSpectrum
import Upq.Aq.BlockWitness
import Upq.Aq.Coefficients

/-! # The real infinitesimal character classification in unitary coordinates -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}

/-- Vogan, Theorem 6.5.12 with Lemma 6.5.4 and Theorem 4.3.16(b).
The parameter on the compact Cartan is extended arbitrarily to the
two determinant characters in a balanced factor. The compact weights
are supplied before proving they are determinant weights. -/
axiom External.thetaClassification (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : ∃ Λ, G.coords.HasMatrixInfinitesimalCharacter X Λ) :
    ∃ D : Vogan.Data p q, D.Cartan ∧
      (∃ (A : D.CompactRows) (μ : Dominant p q), A.Fine ∧ A.Translates μ.val ∧ G.Occurs X μ) ∧
      ∃ Y : Representations.{0} G.pair, D.Series G .negative D.degree Y ∧
        ∃ f : X ⟶ Y, Function.Injective (linearMap f)

namespace Vogan.Data
variable (D : Data p q)

/-- Reflection of both isotropic coordinates in each plane fixes
the unpaired coordinates. -/
def reflect : D.Index ≃ D.Index := Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm

theorem negative_spectrum (e : Fin (p+q) ≃ D.Index) :
    (List.ofFn (fun i ↦ D.lambda (e i).1 - D.radial (e i))).Perm
      D.datum.signedCoordinateList := by
  have he (v : D.Index) : D.radial (D.reflect v) = -D.radial v :=
    BlockInduction.exponent_rev (d := D.datum) v.1 v.2
  have h : (fun i ↦ D.lambda (e i).1 - D.radial (e i)) = D.character ∘ e.trans D.reflect := by
    funext i
    rw [Function.comp_apply,Equiv.trans_apply,character,he,sub_eq_add_neg]
    rfl
  rw [h]
  exact D.spectrum _

theorem restrict_character {Λ : Fin (p+q) → ℝ} (f : X ⟶ Y)
    (hf : Function.Injective (linearMap f)) (h : G.coords.HasMatrixInfinitesimalCharacter Y Λ) :
    G.coords.HasMatrixInfinitesimalCharacter X Λ := by
  have hY := unitaryMatrixInfinitesimalCharacter_projection G.coords Y Λ _
    (lowerCartanProjection_spec _) h
  exact unitaryMatrixInfinitesimalCharacter_of_projection G.coords X Λ
    (hY.of_injective (linearMap f) hf (Invariant.map_rho f))

end Vogan.Data

/-- The two-row formulation of the classification, including the signed
infinitesimal character and the prescribed constituent in the dominant chamber. -/
theorem External.classification (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : ∃ Λ, G.coords.HasMatrixInfinitesimalCharacter X Λ) :
    ∃ (d : UnitaryBlockDatum p q) (hd : d.IsValid),
      G.Lowest X ⟨d.lowestWeight,hd.2.2.2.2.2.2⟩ ∧
      (∃ Λ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
        G.coords.HasMatrixInfinitesimalCharacter X Λ) ∧
    G.coords.InInducedSeries d X := by
  obtain ⟨_,hd,⟨_,μ,hA,ht,ho⟩,Y,hY,f,hf⟩ := External.thetaClassification hc hi hs
  obtain ⟨D,h,hm,hy⟩ := hA.standard hd ht hY
  have hs : X.IsSubquotient Y := ⟨X,f,𝟙 _,hf,Function.surjective_id⟩
  obtain ⟨e,he⟩ := h.negative_character hy
  have hl := h.lowest hy hs hm ho
  have hμ : (⟨D.datum.lowestWeight,h.valid.2.2.2.2.2.2⟩ : Dominant p q) = μ :=
    Subtype.ext (h.weight_eq.trans hm.symm)
  exact ⟨D.datum,h.valid,hμ.symm ▸ hl,⟨_,D.negative_spectrum e,
    Vogan.Data.restrict_character f hf he⟩,
    h.selects_iff.mpr (Vogan.Data.change h hc hi hm ho ⟨Y,hy,hs⟩ .positive)⟩

open Upq.Aq.Blocks
variable {L : Multiset ℤ}

theorem External.labels (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : Spectrum G X L) :
    ∃ D : Blocks, D.Labels G X ∧ D.Coordinates (p+q) L := by
  have ⟨f,_,hf⟩ := hs
  obtain ⟨d,hd,hμ,⟨Λ,hΛ,h⟩,hQ⟩ := External.classification hc hi ⟨_,hf⟩
  exact ⟨unordered d,⟨valid hd,d,hd,rfl,⟨_,rfl,hμ⟩,hQ⟩,coordinates hi.1 hs hΛ h⟩

end Upq.Aq
end
