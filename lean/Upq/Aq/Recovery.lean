import Upq.Aq.ThetaClassification
import SharedGK.Subquotients.Subobjects
import ClassicalFPP.SectionThreeRealization
import Upq.Aq.InductionByStages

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

private theorem triples {R : Blocks → Blocks → Prop} {U D W : Blocks}
    (h₁ : R U D) (h₂ : R D W) (h₃ : R U W) :
    ∀ i j : Fin 3, i < j → R (![U,D,W] i) (![U,D,W] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃ | contradiction

/-- Specialization to the two exterior determinant lines. -/
theorem External.separatedPartition {K : UnitaryPair 0 m} {A B U W : Blocks}
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (ha : A.Labels K (DetPower.line K M)) (hd : D.Labels G X)
    (hb : B.Labels K (DetPower.line K (-M)))
    (hu : A.restore (↑(p+q+m : ℕ)) = U) (hw : B.restore (-(↑(p+q+m : ℕ))) = W)
    (h₁ : U.earlier D) (h₂ : D.earlier W) (h₃ : U.earlier W)
    (hj : (U+D+W).Valid p (q+2*m))
    {hn : 0 < p+q} {hm : 0 < 0+m} (he : ExtendsBy M hn hm G H X Y)
    (hs : D.Coordinates (p+q) L) (hg : Gaps (p+q) M L) (_hy : Y.IsIrreducible) :
    ∃ T : Representations.{0} H.pair, T.IsHarishChandra ∧ T.IsIrreducible ∧
      (U+D+W).Labels H T ∧ T.IsSubquotient Y := by
  obtain ⟨P,Z,hp,he⟩ := he
  obtain ⟨C⟩ := Relative.product_coordinates hp
  obtain ⟨a,b,c⟩ := three_restrictions ha.1 hd.1 hb.1 hu hw h₁ h₂ h₃
  obtain ⟨u,v,w⟩ := three_ranges hs hg
    ((determinant_unique ha) ▸ hu) ((determinant_unique hb) ▸ hw)
  have hex := frame_exponents M hn hm
  refine External.consecutiveInduction P.theta_stable (C.harishChandra hc hi) (C.irreducible hi)
    ![U,D,W] hj ?_ (triples h₁ h₂ h₃) (triples u v w) ?_ he
  · change (∑ i : Fin 3, ![U,D,W] i) = _
    simp [Fin.sum_univ_succ,add_assoc]
  change ∀ i : Fin 3, ∃ R, (U+D+W).Restricts (![U,D,W] i) R ∧ Factor P Z i R
  intro i
  fin_cases i
  · exact ⟨A,a,C.outer_factor rfl rfl (by intro h; exact absurd (congrArg Fin.val h) (by decide : (0:ℕ) ≠ 1))
      hex.1 (DetPower.line_hc K M) ha hi⟩
  · exact ⟨D,b,C.middle_factor hc hi hd⟩
  exact ⟨B,c,C.outer_factor rfl rfl (by intro h; exact absurd (congrArg Fin.val h) (by decide : (2:ℕ) ≠ 1))
    hex.2.2 (DetPower.line_hc K (-M)) hb hi⟩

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
