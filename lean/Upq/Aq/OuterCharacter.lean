import Upq.Aq.NestedData
import Upq.Aq.ProductSubquotient

/-! # The good range in the coordinates of the Levi infinitesimal character -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq
open Upq.Aq.Blocks
variable {p q r s : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}

namespace Vogan.Data

theorem gamma_mem (D : Data p q) (x : D.Index) :
    D.gamma x ∈ (D.datum.block x.1).signedCoordinateList := by
  apply Multiset.mem_coe.mp
  rw [← D.factor_spectrum]
  refine Multiset.mem_map.mpr ⟨x.2.rev,by simp,?_⟩
  change D.character (D.reflect x) = _
  rw [character,D.reflected,← sub_eq_add_neg]
  rfl

private theorem add_outer {b : UnitaryBlock} {x : ℝ} (hx : x ∈ b.signedCoordinateList)
    (i : Fin I.length) :
    x + outer I i ∈ ({b with twiceContent := b.twiceContent + detWeight I i} :
      UnitaryBlock).signedCoordinateList := by
  rw [UnitaryBlock.mem_signedCoordinateList_iff] at hx ⊢
  unfold outer
  rcases hx with ⟨j,hj|hj⟩|⟨hn,he⟩
  · left; exact ⟨j,.inl (by simp only [hj,UnitaryBlock.content,Int.cast_add]; ring)⟩
  · left; exact ⟨j,.inr (by simp only [hj,UnitaryBlock.content,Int.cast_add]; ring)⟩
  right; exact ⟨hn,by simp [he,UnitaryBlock.content,add_div]⟩

theorem coordinate {D : Data p q} {E : Data r s} {t : Fin D.length → Fin I.length}
    {i : Fin I.length} (H : Bottom D.datum I t i E.datum) (x : E.Index) :
    ∃ k, t k = i ∧ E.gamma x + outer I i ∈ (D.datum.block k).signedCoordinateList := by
  obtain ⟨g,_,hs,hb,_⟩ := H
  refine ⟨g x.1,(hs _).mp ⟨_,rfl⟩,?_⟩
  rw [hb x.1]
  exact add_outer (E.gamma_mem x) i

end Vogan.Data

namespace Blocks.Factors
open Vogan.Data
variable {F : Factors P}

abbrev Characters (F : Factors P) := ∀ i, Fin (F.r i + F.s i) → ℝ
abbrev Parameters (F : Factors P) := ∀ i, Vogan.Data (F.r i) (F.s i)

/-- Strict positivity of Λ + ρ(u') on each root of the outer
nilradical. No condition is placed on roots within a Levi factor. -/
def Positive (F : Factors P) (Λ : F.Characters) : Prop :=
  ∀ i j, i < j → ∀ a b, Λ j b + outer I j < Λ i a + outer I i

theorem positive {D : Vogan.Data p q} {t : Fin D.length → Fin I.length}
    {E : F.Parameters} (H : ∀ i, Bottom D.datum I t i (E i).datum)
    (hg : ∀ j k, t j < t k → ∀ x ∈ (D.datum.block j).signedCoordinateList,
      ∀ y ∈ (D.datum.block k).signedCoordinateList, y < x)
    (f : ∀ i, Fin (F.r i + F.s i) ≃ (E i).Index) :
    F.Positive (fun i ↦ (E i).gamma ∘ f i) := by
  intro i j hij a b
  obtain ⟨k,hk,hx⟩ := coordinate (H i) (f i a)
  obtain ⟨l,hl,hy⟩ := coordinate (H j) (f j b)
  exact hg _ _ (by rwa [hk,hl]) _ hx _ hy

end Blocks.Factors
end Upq.Aq
end
