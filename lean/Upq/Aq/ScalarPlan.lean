import Upq.Aq.Prescription
import Upq.Aq.ActionSigns
import Upq.Aq.Reduction

/-! # Choosing the one or two strings required at the original rank -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}

open ClassicalFPP

/-- The two rank bounds and the mixed inequality. The unused row
counts are precisely the exterior degrees in Lemma 29.1. -/
def RankSigns : Prop :=
  ∀ {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair} {D S R : Rows} {r s : ℕ},
    0 < p → 2*p < q → X.IsHarishChandra → X.IsIrreducible →
    X.IsUnitarizable G.context.conjugation → Represents G X D (origin p q) →
    Chain D 0 S r → Chain (dual D) (origin p q) R s →
    r ≤ p ∧ s ≤ p ∧ (r < p → s < p → polynomial (dual S) (origin p q))

/-- Both strings are kept when the shift is undone. -/
theorem two_bands (hs : ExteriorSigns) (hp : positive D)
    (hf : Forward D c) (hr : Reverse D d) (hc : Above c d)
    (hm : Step D c.lo c.hi S) (hq : polynomial (dual S) (-d.hi)) :
    Design D [c,d] := by
  obtain ⟨ha,_,hb⟩ := hf.after hs hp hm
  have hd : Reverse S d :=
    ⟨hq,hm.preserve hr.2 hc.1 hc.2 (hf.across hp) (hr.across hp)⟩
  have he : Higher c.up d := by
    obtain ⟨h₁,h₂⟩ := hc
    simp [Higher,Band.up]
    omega
  have h : Design S [c.up,d] := simultaneous hs ha (by simp [Separated,he])
    (prescribed_cons.mpr ⟨hb,by simpa [Prescribed] using hd⟩)
  apply Design.back hp hf hm ha hb _ h
  simp only [List.mem_singleton,forall_eq]
  intro e
  exact he.1.ne (congrArg Band.lo e)

def OneReturn (D : Rows) (p q : ℕ) : Prop := ∃ c : Band,
  c.lo = 0 ∧ c.hi = (q:ℤ)-p-1 ∧ Across D c.lo c.hi ∧ Design D [c]

def TwoReturn (D : Rows) (p q : ℕ) : Prop := ∃ c d : Band,
  c.lo = 0 ∧ d.hi = (q:ℤ)-p-1 ∧ Above c d ∧
    Across D c.lo c.hi ∧ Across D d.lo d.hi ∧ Design D [c,d]

variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

theorem intervals (hs : ExteriorSigns) (hg : RankSigns)
    (hp : 0 < p) (hq : 2*p < q)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hu : X.IsUnitarizable G.context.conjugation)
    (hx : Represents G X D (origin p q)) :
    OneReturn D p q ∨ TwoReturn D p q := by
  have hD : positive D := hx.positive hu
  obtain ⟨ht,hz⟩ := hx.signs hu
  obtain ⟨S,r,hr⟩ := chain_exists D 0
  obtain ⟨R,s,hs'⟩ := chain_exists (dual D) (origin p q)
  obtain ⟨ha,hb,hm⟩ := hg hp hq hc hi hu hx hr hs'
  have hn := hx.1
  let c : Band := ⟨0,(q:ℤ)-r-1,by omega⟩
  let d : Band := ⟨(s:ℤ)-p,(q:ℤ)-p-1,by omega⟩
  have h₁ : Step D c.lo c.hi S := ⟨r,hr,by simp only [stopLabel,c]; omega⟩
  have h₂ : Step (dual D) (-d.hi) (-d.lo) R := by
    rw [show -d.hi = origin p q by unfold origin; simp only [d]; omega]
    exact ⟨s,hs',by simp only [stopLabel,d,dual_card,origin]; omega⟩
  have h₃ : Forward D c := ⟨ht,h₁.exact⟩
  have hd : -d.hi = origin p q := by simp only [d,origin]; omega
  have h₄ : Reverse D d := ⟨by rw [hd]; exact hz,h₂.exact⟩
  rcases ha.eq_or_lt with he|he
  · left
    refine ⟨c,rfl,by simp [c,he],h₃.across hD,Design.reflect ?_⟩
    exact simultaneous hs ((dual_positive D).mpr hD) (by simp [Separated])
      (by simpa [Prescribed] using h₃.flip)
  rcases hb.eq_or_lt with hh|hh
  · exact .inl ⟨d,by simp [d,hh],rfl,h₄.across hD,
      simultaneous hs hD (by simp [Separated]) (by simpa [Prescribed] using h₄)⟩
  have e : Above c d := by simp only [Above,c,d]; omega
  exact .inr ⟨c,d,rfl,rfl,e,h₃.across hD,h₄.across hD,
    two_bands hs hD h₃ h₄ e h₁ (by rw [hd]; exact hm he hh)⟩

/-- The output at the smaller rank of the column construction. -/
def ReturnToRank : Prop :=
  ∀ {p q : ℕ} {D : Rows} (G : UnitaryPair p q),
    0 < p → 2*p < q → D.card = q → positive D →
    OneReturn D p q ∨ TwoReturn D p q →
    ∃ Y : Representations.{0} G.pair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      Presentation G Y ∧ Represents G Y D (origin p q)

theorem scalar (hs : ExteriorSigns) (hg : RankSigns) (hr : ReturnToRank) : UpperCriterion := by
  intro p q hp hq G X hc hi hl hu hw
  obtain ⟨T,_,_,hx,hD,_⟩ := positive_list (by omega) (by omega) hc hi hl hu hw
  obtain ⟨Y,hy,hy',hP,ht⟩ := hr G hp hq hx.1 hD (intervals hs hg hp hq hc hi hu hx)
  obtain ⟨e⟩ := hx.unique ht hc hi hy hy'
  exact hP.transport e

theorem from_lists (hs : ExteriorSigns) (hg : RankSigns) (hr : ReturnToRank)
    (G : UnitaryPair p q) : G.Theorem13 := reduction (scalar hs hg hr) G

end Upq.Aq
