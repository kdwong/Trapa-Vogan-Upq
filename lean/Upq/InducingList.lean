import Upq.EndpointLattice

/-! # Lists attached to a real parabolic parameter -/

noncomputable section
namespace Upq.Angular
variable {p n d : ℕ} {γ : Weight n} {ν : Fin n → ℝ} {r : ℤ} {D : Rows}

structure Encodes (D : Rows) (r : ℤ) (γ : Weight n) (ν : Fin n → ℝ) : Prop where
  characters_eq : ClassOf r D = characters γ ν
  presentation : ∃ A : Order n, A.Presents D ∧ translate A.γ r = γ

theorem Encodes.weight (h : Encodes D r γ ν) {A : Order n} (ha : A.Presents D) :
    translate A.γ r = γ := by
  obtain ⟨B,hb,he⟩ := h.presentation
  rw [Order.same_γ ha hb,he]

theorem Encodes.card (h : Encodes D r γ ν) : D.card = n := by
  obtain ⟨A,ha,_⟩ := h.presentation
  exact A.card D ha

theorem Encodes.characters (h : Encodes D r γ ν) {A : Order n} (ha : A.Presents D) :
    characters γ A.ν = characters γ ν := by
  have hh := A.characters_eq r
  rwa [h.weight ha,ha.1,h.characters_eq] at hh

theorem list_of_character (hp : p = n+d) {Λ : Fin (p+n) → ℝ}
    (h : ShiftedIntegral Λ) (ha : Antitone γ) (hn : ∀ i, 0 ≤ ν i)
    (hu : ∀ i, ∃ j, Λ j = (γ i : ℝ)/2 + ν i)
    (hv : ∀ i, ∃ j, Λ j = (γ i : ℝ)/2 - ν i) :
    ∃ D, Encodes D (d+1) γ ν := by
  obtain ⟨f,hf⟩ := rows_of_character hp h γ ν hn hu hv
  have hγ (i) : (f i).γ + (d+1 : ℤ) = γ i := congrArg Prod.fst (hf i)
  have hs : Antitone (Row.γ ∘ f) := by
    intro i j hij
    exact le_of_add_le_add_right ((hγ j).trans_le ((ha hij).trans_eq (hγ i).symm))
  obtain ⟨A,he,hp'⟩ := Order.present f hs
  refine ⟨_,?_,A,hp',?_⟩
  · rw [ClassOf,Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ hf i
  · funext i
    rw [translate,Order.γ,he]
    exact hγ i

end Upq.Angular
