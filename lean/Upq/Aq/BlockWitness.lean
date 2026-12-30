import AlgebraicFPP.UnitaryAngularIntegrality
import ClassicalFPP.SectionFourUnitaryBlockSites
import Upq.Aq.Parameters
import Upq.Aq.SpectrumUnique

/-! # From an ordered block datum to a multiset of blocks -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*m)}
  {X V : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ} {D E : Blocks} {d : UnitaryBlockDatum p q}

namespace Blocks

def unordered (d : UnitaryBlockDatum p q) : Blocks := List.ofFn d.block

/-! ## Parity from the actual lowest compact weight -/

theorem entry_int (hd : d.IsValid) (k : Fin d.length) :
    ∃ a z : ℤ, (a = 1 ∨ a = -1) ∧ (d.block k).content - d.rhoRadical k +
        (a:ℝ) * (d.block k).orientationOffset = (z:ℝ) := by
  have hi := d.angularRow_integral hd k
  rcases Nat.add_pos_iff_pos_or_pos.mp (hd.1 k).1 with ht|hb
  · obtain ⟨z,hz⟩ := hi.2.2.1 ⟨0,ht⟩
    exact ⟨1,z,.inl rfl,by simpa only [Int.cast_one,one_mul] using! hz⟩
  obtain ⟨z,hz⟩ := hi.2.2.2 ⟨0,hb⟩
  exact ⟨-1,z,.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] using! hz⟩

theorem parity (hd : d.IsValid) (k : Fin d.length) :
    ((d.block k).twiceContent + (p:ℤ) + q +
      (if (d.block k).shape = .rectangle then 0 else 1)) % 2 = 0 := by
  obtain ⟨a,z,ha,hz⟩ := entry_int hd k
  let L : ℤ := ∑ j, if j < k then ((d.block j).topSize : ℤ) + (d.block j).bottomSize else 0
  have hL : SectionFour.unitaryDatumLowerSize d k = (L : ℝ) := by
    simp [SectionFour.unitaryDatumLowerSize,L]
  have h₂ : (d.block k).twiceContent + (p:ℤ) + q - (d.block k).topSize -
      (d.block k).bottomSize + a * SectionFour.unitaryOrientationStep (d.block k) = 2 * (z+L) := by
    apply Int.cast_injective (α := ℝ)
    rw [SectionFour.unitaryDatum_rhoRadical_lowerSize d hd k,hL] at hz
    unfold UnitaryBlock.content at hz
    push_cast
    rw [SectionFour.unitaryOrientationStep_cast]
    linarith
  have hv := (hd.1 k).2.1
  rcases ha with rfl|rfl <;> cases he : (d.block k).shape <;>
    simp only [he,SectionFour.unitaryOrientationStep,reduceCtorEq,if_false,if_true,one_mul,neg_one_mul] at h₂ hv ⊢ <;> omega

theorem valid (hd : d.IsValid) : (unordered d).Valid p q := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [unordered,← Fin.univ_val_map,Multiset.map_map]
    exact size_sum d.topBlock (fun j ↦ (d.block j).topSize) hd.2.2.1
  · rw [unordered,← Fin.univ_val_map,Multiset.map_map]
    exact size_sum d.bottomBlock (fun j ↦ (d.block j).bottomSize) hd.2.2.2.1
  · rw [unordered,Multiset.map_coe,List.map_ofFn,Multiset.coe_nodup,List.nodup_ofFn]
    intro i j h
    apply hd.2.1.injective
    exact congrArg (fun z : ℤ ↦ (z:ℝ)/2) h
  intro b hb
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hb)
  exact ⟨hd.1 k,parity hd k⟩

end Blocks

section
/-! ## Block parameters and the central character -/

open Blocks Central ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real infinitesimal character classification, Wong–Zhang §2.2,
Method I. This uses the lowest compact type and the inducing
coordinates of the actual designated constituent. -/
axiom External.classification (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : ∃ Λ, G.coords.HasMatrixInfinitesimalCharacter X Λ) :
    ∃ (d : UnitaryBlockDatum p q) (hd : d.IsValid),
      G.Lowest X ⟨d.lowestWeight,hd.2.2.2.2.2.2⟩ ∧
      (∃ Λ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
        G.coords.HasMatrixInfinitesimalCharacter X Λ) ∧
    G.coords.InInducedSeries d X

theorem Blocks.coordinates (hi : Nontrivial X.V) (hs : Spectrum G X L)
    {Λ : Fin (p+q) → ℝ} (h : (List.ofFn Λ).Perm d.signedCoordinateList)
    (hΛ : G.coords.HasMatrixInfinitesimalCharacter X Λ) :
    (unordered d).Coordinates (p+q) L := by
  obtain ⟨f,rfl,hf⟩ := hs
  rw [Coordinates,unordered,Multiset.coe_bind,Multiset.map_coe,List.map_ofFn,Multiset.coe_eq_coe]
  exact h.symm.trans ((G.coords.character_iff_permutation X _ _ hf).mp hΛ)

theorem External.labels (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : Spectrum G X L) :
    ∃ D : Blocks, D.Labels G X ∧ D.Coordinates (p+q) L := by
  have ⟨f,_,hf⟩ := hs
  obtain ⟨d,hd,hμ,⟨Λ,hΛ,h⟩,hQ⟩ := External.classification hc hi ⟨_,hf⟩
  exact ⟨unordered d,⟨valid hd,d,hd,rfl,⟨_,rfl,hμ⟩,hQ⟩,coordinates hi.1 hs hΛ h⟩
end

end Upq.Aq

end
