import Upq.ElementaryMaps

/-! # The pairing obtained by composing the elementary intertwiners -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular Angular.Order

theorem Angular.Space.product_append {n} (L : Space n) (γ : Angular.Weight n)
    (w v : List (Crossing n)) :
    L.product γ (w++v) = L.product γ v * L.product γ w := by
  induction w with
  | nil => simp [Space.product]
  | cons c w ih => rw [List.cons_append,Space.product,Space.product,ih,mul_assoc]

namespace Picture
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {C : Picture G T γ} {π : Actions G T} {A : Order n}

theorem OnWeights.append {J K : Module.End ℂ T.V} {w v : List (Crossing n)}
    (hj : C.OnWeights J w) (hk : C.OnWeights K v) : C.OnWeights (K*J) (w++v) := by
  intro L hl S x hs
  rw [Space.product_append,Module.End.mul_apply]
  exact hk L hl _ _ (hj L hl S x hs)

theorem Family.intertwiner (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |γ i| ≤ ((p-n : ℕ) : ℤ))
    {s t : Signed n} {w : List (Crossing n)}
    (h : Route s t w) (hp : (indices A.start).Perm (indices s))
    (hw : ∀ c ∈ w, c.i ≠ c.j ∧ 0 ≤ c.x) :
    ∃ J, Carries G T π s t J ∧ C.OnWeights J w := by
  induction h with
  | nil => exact ⟨1,Carries.one,trivial⟩
  | turn s i x hx =>
    obtain ⟨J,hj,hs⟩ := hf.cone s i x hx hp
    exact cone_map hj hs hx (hb i)
  | swap s r i j x y c hl ha =>
    obtain ⟨hne,ht⟩ := hw c List.mem_cons_self
    obtain ⟨J,hj,hs⟩ := hf.plane s r i j x y c hl ha hne ht hp
    exact plane_map hj hs ht hc hne
  | join h₁ _ ih₁ ih₂ =>
    obtain ⟨J,hj,hu⟩ := ih₁ hp (fun c hm ↦ hw c (List.mem_append.mpr (.inl hm)))
    obtain ⟨K,hk,hv⟩ := ih₂ (hp.trans h₁.perm) (fun c hm ↦ hw c (List.mem_append.mpr (.inr hm)))
    exact ⟨K*J,hk.mul hj,hu.append hv⟩

theorem Family.route_pairing {w : List (Crossing n)} (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |γ i| ≤ ((p-n : ℕ) : ℤ)) (h : Route A.start A.finish w)
    (hw : ∀ c ∈ w, c.i ≠ c.j ∧ 0 ≤ c.x) :
    ∃ J, G.Invariant T (C.Pair J) ∧ C.OnWeights J w := by
  obtain ⟨J,hj,hs⟩ := hf.intertwiner hc hb h (List.Perm.refl _) hw
  refine ⟨J,⟨?_,?_⟩,hs⟩
  · intro Z x y
    change C.metric (T.action Z x) (J y) =
      C.metric x (J (-(T.action (G.context.conjugation.lie Z) y)))
    rw [hf.opposite,map_neg J,← hf.start (G.context.conjugation.lie Z),hj.lie]
  · intro k x y
    change C.metric (RationalComodule.atPoint (G.context.conjugation.coordinate.point k).ofConv
      T.coaction x) (J (RationalComodule.atPoint k.ofConv T.coaction y)) = C.metric x (J y)
    rw [hj.compact,hf.metric]

theorem Family.pairing (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |γ i| ≤ ((p-n : ℕ) : ℤ)) {D : Rows} (ha : A.Presents D) :
    ∃ J, G.Invariant T (C.Pair J) ∧ C.OnWeights J A.word :=
  hf.route_pairing hc hb A.path (A.regular ha)

end Picture
end Upq
