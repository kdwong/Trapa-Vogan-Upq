import Upq.InducingList
import Upq.LowerType
import Upq.TwistExchange
import Upq.CompactHighest

/-! # Passage between normalized lists and Harish–Chandra modules

The hypothesis Compare is the part of Proposition 5.3 needed to pass
between the given form and the compact opposition operator. -/

noncomputable section
namespace Upq.Datum
open Angular
variable (D : Datum)

def Compare (R : Rows) (γ : Angular.Weight D.q) : Prop :=
  ∀ (A : Order D.q), A.Presents R → ∀ (L : Space D.q) (δ : Angular.Weight D.q)
    (h : L.Simple δ),
    D.G.NonnegativeAt D.X D.H (dominantLower D.p h.dominant) ↔ A.AtCharacter L γ

variable {D} {R : Rows} {γ : Angular.Weight D.q} {ν : Fin D.q → ℝ} {r : ℤ}

theorem Compare.tests (cmp : D.Compare R γ) (enc : Encodes R r γ ν)
    (he : D.τ.val = lowerType D.p γ) (ht : D.CompactTests) : Opposition.tests R := by
  intro n
  have hk := enc.card
  intro A ha
  have hn := (A.card _ ha).symm.trans hk
  subst n
  intro δ hδ L hL
  have hc := enc.weight ha
  have hi := hδ.translate r
  rw [hc] at hi
  obtain ⟨i,j,hij,hchange⟩ := lower_first (p := D.p) hi
  rw [← he] at hchange
  have htest := ht (dominantLower D.p hi.1) i j hij hchange
  have hpos := (cmp A ha (L.twist r) _ (hL.twist r)).mp htest
  rw [← hc] at hpos
  exact (A.at_angular L).mp ((A.translated L ha r A.γ).mp hpos)

theorem Compare.nonnegative (cmp : D.Compare R γ) (enc : Encodes R r γ ν)
    (hp : Opposition.positive R) (μ : D.Weight) (hμ : D.UpperFixed μ) :
    D.G.NonnegativeAt D.X D.H μ := by
  obtain ⟨δ,hd,he⟩ := D.lower_type μ hμ
  obtain ⟨L,hL⟩ := Angular.Space.External.simple hd
  obtain ⟨A,ha,hγ⟩ := enc.presentation
  rw [show μ = dominantLower D.p hd from Subtype.ext he]
  apply (cmp A ha L δ hL).mpr
  rw [← A.translated L ha (-r) γ,← hγ,translate_neg,A.at_angular]
  exact hp A ha _ (hL.rational.twist (-r))

end Upq.Datum
