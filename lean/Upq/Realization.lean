import Upq.StandardPair
import Upq.FlagIntertwiners
import Upq.HermitianDescent
import Upq.PrincipalQuotient

/-! # Realization of an arbitrary radially ordered list

The upper rank may be increased freely. No positivity is required of
the opposition form, except on its normalizing line. -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
open Angular
variable {p n : ℕ}

namespace Angular.Order

structure Realization (A : Order n) where
  p : ℕ
  G : UnitaryPair p n
  T : Representations.{0} G.pair
  hc : T.IsHarishChandra
  a : Axes p n
  C : Picture G T A.γ
  differential : a.Differential (G.units T) A.γ A.ν A.σ C.ev
  reciprocity : C.Reciprocity
  J : Module.End ℂ T.V
  onWeights : C.OnWeights J A.word
  Y : G.SimpleQuotient T
  H : G.Form Y.Y
  nd : H.toForm.Nondegenerate
  comparison : ∀ x y, C.Pair J x y = H.toForm (Y.map x) (Y.map y)

variable {A : Order n} {R : Rows}

/-- The lowest compact type of the tempered member occurs in every simple
quotient of the flag representation at a decreasing nonnegative parameter. -/
theorem flag_lowest (A : Order n) (G : UnitaryPair p n) {d : ℕ} {γ : Weight n}
    (hp : p = n+d) (ha : Antitone γ) (hb : ∀ i, |γ i| ≤ (d:ℤ))
    (hν : Antitone (A.ν ∘ A.σ)) :
    ∃ T : Representations.{0} G.pair, ∃ F : G.Flag T γ A.ν A.σ, F.HasPicture (A := A) ∧
      ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p ha) := by
  obtain ⟨T,F,hpict⟩ := Upq.External.flagIntertwiners G (by omega) γ A
  exact ⟨T,F,hpict,F.lowest_quotients hp ha hb A.nonnegative hν⟩

theorem exists_rank (A : Order n) :
    ∃ p, ∃ _ : UnitaryPair p n, n ≤ p ∧ ∀ i, |A.γ i| ≤ ((p-n:ℕ):ℤ) := by
  let d := ∑ i, (A.γ i).natAbs
  obtain ⟨G⟩ := Upq.External.standardPair (n+d) n
  refine ⟨_,G,Nat.le_add_right _ _,fun i ↦ ?_⟩
  have hi : (A.γ i).natAbs ≤ d :=
    single_le_sum (f := fun j ↦ (A.γ j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  rw [Nat.add_sub_cancel_left,abs_le]
  omega

theorem realize_rank (hA : A.Presents R) (G : UnitaryPair p n)
    (hp : n ≤ p) (hb : ∀ i, |A.γ i| ≤ ((p-n : ℕ) : ℤ)) : Nonempty A.Realization := by
  have ha := hA.2.1
  obtain ⟨T,F,hpict,hs⟩ := A.flag_lowest G (show p = n+(p-n) by omega) ha hb hA.2.2
  obtain ⟨C,he,hc,π,hf⟩ := hpict
  obtain ⟨Y⟩ := UnitaryPair.some_quotient F.hc (Picture.occurs hc F.hc ha)
  obtain ⟨J,hj,hw⟩ := hf.pairing hc hb hA
  obtain ⟨L,hL⟩ := Space.External.simple ha
  obtain ⟨S,_,hpos,hre⟩ := hw.normalization hc hL (fun c h ↦ (A.regular hA c h).1)
  obtain ⟨H,hn,hh⟩ := Y.normalized F.hc hs (Picture.line hc F.hc ha) hj L S hpos hre
  exact ⟨⟨p,G,T,F.hc,F.a,C,by rw [he]; exact F.differential,hc,J,hw,Y,H,hn,hh⟩⟩

theorem realize (hA : A.Presents R) : Nonempty A.Realization := by
  obtain ⟨_,G,hp,hb⟩ := A.exists_rank
  exact realize_rank hA G hp hb

end Angular.Order
end Upq
