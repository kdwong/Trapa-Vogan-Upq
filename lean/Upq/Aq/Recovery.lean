import SharedGK.Subquotients.Subobjects
import ClassicalFPP.SectionThreeRealization
import Upq.Aq.RestoreLabels

/-! # Cancellation of separated exterior factors

We use the lowest-type constituent associated with the partition.
Since the two large inductions are irreducible, cancellation works at
one separated value of the exterior exponent.
-/
noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*m)}
  {X V : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ} {D E : Blocks} {d : UnitaryBlockDatum p q}

open Blocks

/-- The separated case of the three-part partition in Wong–Zhang,
§2.3, (6)–(7). We require the coordinate gaps and irreducibility of
the enlarged module. The identification of the restored parameters
with those of this right induction remains an external input. -/
axiom External.separatedPartition {K : UnitaryPair 0 m} {A B U W : Blocks}
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (ha : A.Labels K (DetPower.line K M)) (hd : D.Labels G X)
    (hb : B.Labels K (DetPower.line K (-M)))
    (hu : A.restore (↑(p+q+m : ℕ)) = U) (hw : B.restore (-(↑(p+q+m : ℕ))) = W)
    (h₁ : U.earlier D) (h₂ : D.earlier W) (h₃ : U.earlier W)
    (hj : (U+D+W).Valid p (q+2*m))
    {hn : 0 < p+q} {hm : 0 < 0+m} (he : ExtendsBy M hn hm G H X Y)
    (hs : D.Coordinates (p+q) L) (hg : Gaps (p+q) M L) (hy : Y.IsIrreducible) :
    ∃ T : Representations.{0} H.pair, T.IsHarishChandra ∧ T.IsIrreducible ∧
      (U+D+W).Labels H T ∧ T.IsSubquotient Y

theorem Blocks.Labels.extend (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hd : D.Labels G X) (hs : D.Coordinates (p+q) L) (hg : Gaps (p+q) M L)
    {hn : 0 < p+q} {hm : 0 < 0+m}
    (he : ExtendsBy M hn hm G H X Y) (hy : Y.IsIrreducible) :
    ∃ T : Representations.{0} H.pair, T.IsHarishChandra ∧ T.IsIrreducible ∧
      (ends (p+q) m M + D).Labels H T ∧ Nonempty (T ≅ Y) := by
  obtain ⟨K⟩ := Upq.External.standardPair 0 m
  obtain ⟨h₁,h₂,h₃,hj,h⟩ := partition_data hd.1 hs hg m
  obtain ⟨T,ht,hit,hT,hc'⟩ := External.separatedPartition hc hi (determinant_labels K hm M)
    hd (determinant_labels K hm (-M)) rfl rfl h₁ h₂ h₃ hj he hs hg hy
  rw [h] at hT
  exact ⟨T, ht, hit, hT,
    SectionThree.nonempty_iso_of_irreducible_subquotient hit hy hc'⟩

/-- Cancellation also holds for two isomorphic targets. -/
theorem recover {Z : Representations.{0} H.pair}
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hs : Spectrum G X L)
    (hv : V.IsHarishChandra) (hj : V.IsIrreducible) (hs' : Spectrum G V L)
    (hg : Gaps (p+q) M L) {hn : 0 < p+q} {hm : 0 < 0+m}
    (he : ExtendsBy M hn hm G H X Y) (hf : ExtendsBy M hn hm G H V Z)
    (hiy : Y.IsIrreducible)
    (hiz : Z.IsIrreducible) (e : Y ≅ Z) :
    Nonempty (X ≅ V) := by
  obtain ⟨D,hd,hl⟩ := External.labels hc hi hs
  obtain ⟨E,he',hl'⟩ := External.labels hv hj hs'
  obtain ⟨U,hu,hiu,hd',⟨u⟩⟩ := hd.extend hc hi hl hg he hiy
  obtain ⟨W,hw,hiw,he'',⟨w⟩⟩ := he'.extend hv hj hl' hg hf hiz
  have eq := (External.langlands hu hiu hw hiw hd' he'').mp ⟨u ≪≫ e ≪≫ w.symm⟩
  exact (External.langlands hc hi hv hj hd he').mpr (cancel_common _ eq)

end Upq.Aq
