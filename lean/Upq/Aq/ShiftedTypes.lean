import Upq.Aq.FactorHighest
import Upq.Aq.OuterCharacter

/-! # Adding twice the noncompact half-sum to a Levi type -/

noncomputable section
open ClassicalFPP
open scoped Classical
namespace Upq.Aq.Blocks.Factors
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}
  {F : Factors P} {μ : Dominant p q} {ξ : F.Types}

/-- Concatenate the shifted weights of the compact Levi factors
in parabolic order. The allocation of equal entries is immaterial. -/
def Shifted (F : Factors P) (ξ : F.Types) (μ : Dominant p q) : Prop :=
  ∃ (a : Fin p → Fin I.length) (b : Fin q → Fin I.length),
    Monotone a ∧ Monotone b ∧ ∀ i,
    (∃ u : Fin (F.r i) ≃ {x // a x = i}, ∀ x,
      μ.val.top (u x).val = (ξ i).val.top x + rowShift I true i) ∧
    (∃ v : Fin (F.s i) ≃ {x // b x = i}, ∀ x,
      μ.val.bottom (v x).val = (ξ i).val.bottom x + rowShift I false i)

theorem shifted {D : Vogan.Data p q} {t : Fin D.length → Fin I.length} {E : F.Parameters}
    (h : D.Standard) (ho : Antitone t) (hμ : μ.val = D.weight)
    (h' : ∀ i, (E i).Standard) (hξ : ∀ i, (ξ i).val = (E i).weight)
    (hb : ∀ i, Bottom D.datum I t i (E i).datum) : F.Shifted ξ μ := by
  refine ⟨t ∘ D.top,t ∘ D.bottom,fun _ _ hij ↦ ho (h.top hij),
    fun _ _ hij ↦ ho (h.bottom hij),fun i ↦ ?_⟩
  rw [hμ,hξ i,← h.weight_eq,← (h' i).weight_eq]
  obtain ⟨_,_,_,_,hv⟩ := hb i
  exact hv

theorem restricted {D : Vogan.Data p q} {t : Fin D.length → Fin I.length} {E : F.Parameters}
    (h : D.Standard) (ho : Antitone t) (h' : ∀ i, (E i).Standard)
    (hb : ∀ i, Bottom D.datum I t i (E i).datum) :
    ∀ i, D.Restriction t i (E i) := by
  have hs : Sizes D.datum I t :=
    fun u i ↦ (hb i).sizes (h' i).valid (F.upper i) (F.lower i) u
  exact fun i ↦ Vogan.Data.restriction h (h' i) ho hs (hb i)

end Upq.Aq.Blocks.Factors
end
