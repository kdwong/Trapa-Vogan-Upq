import Upq.FirstAuxiliary

/-! # The converse Pieri implication in Section 7.1 -/

noncomputable section
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {D : Rows} {γ β : Weight n}

theorem First.steps (h : First γ β) (ha : Antitone γ) :
    ∃ δ, Subtract γ δ ∧ AddBox δ β := by
  obtain ⟨hb,i,j,hij,rfl⟩ := h
  refine ⟨γ - box j,⟨?_,j,rfl⟩,hb,i,(sub_add_eq_add_sub _ _ _).symm⟩
  intro k l hkl
  rcases hkl.eq_or_lt with he|hlt
  · rw [he]
  have hk := ha hkl
  have hc := hb hkl
  simp only [Pi.sub_apply,Pi.add_apply,box] at hc ⊢
  by_cases e : k = j
  · have hn := hij.trans_le (e ▸ hkl)
    subst k
    simp [Ne.symm hij.ne,hlt.ne',hn.ne'] at hc ⊢
    exact hc
  · split_ifs <;> omega

namespace Opposition

def firstSpaces (D : Rows) := ∀ {n : ℕ} (A : Order n), A.Presents D →
    ∀ δ, Subtract A.γ δ → ∀ L : Space n, L.Simple δ → A.Nonnegative L.defining

theorem tests_iff : tests D ↔ firstSpaces D := by
  constructor
  · intro ht _ _ ha _ hd _ hl
    exact first_auxiliary ht ha hd hl
  · intro ht n A ha β hb L hl
    obtain ⟨δ,hd,hb'⟩ := hb.steps ha.2.1
    obtain ⟨M,hm⟩ := Space.External.simple hd.1
    obtain ⟨U,hu⟩ := (Space.External.pieri hm).1
    obtain ⟨i,hi⟩ := hu.2 β hb'
    have hs := U.simple i
    rw [hi] at hs
    obtain ⟨x,hx,h0,hk⟩ := hs.highest
    have hw := (U.emb i).weight hx
    have hn : (U.emb i).f x ≠ 0 := by
      simpa using (U.emb i).injective.ne h0
    obtain ⟨e,_⟩ := Space.External.highestCopy hl hm.rational.defining hw hn
      (fun j k hjk ↦ by rw [(U.emb i).equiv,hk j k hjk,map_zero])
    intro v hv
    have hpos := ht A ha δ hd M hm (e.f v) (e.weight hv)
    rw [e.opposition hl.rational hm.rational.defining,e.isometry] at hpos
    exact hpos

end Opposition
end Upq.Angular
