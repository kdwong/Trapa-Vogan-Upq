import Upq.SimpleQuotient

/-! # Direct sums under induction in stages -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq

/-- The full subcategory of Harish–Chandra modules. -/
abbrev UnitaryPair.HC {p q : ℕ} (G : UnitaryPair p q) :=
  ObjectProperty.FullSubcategory (fun X : Representations.{0} G.pair ↦ X.IsHarishChandra)

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {n : ℕ}

/-- A direct decomposition with the given summands. -/
def Decomposition (M : C) (U : Fin n → C) : Prop :=
  ∃ (ι : ∀ i, U i ⟶ M) (π : ∀ i, M ⟶ U i), (∀ i, ι i ≫ π i = 𝟙 (U i)) ∧
    (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ (∑ i, π i ≫ ι i) = 𝟙 M

theorem Decomposition.induce {Z : C} {V : Fin n → C} (h : Decomposition Z V)
    (F : C ⥤ D) [F.Additive] {M : D} (e : M ≅ F.obj Z) :
    Decomposition M (fun i ↦ F.obj (V i)) := by
  obtain ⟨ι,π,hι,hπ,he⟩ := h
  refine ⟨fun i ↦ F.map (ι i) ≫ e.inv,fun i ↦ e.hom ≫ F.map (π i),?_,?_,?_⟩
  · intro i
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← F.map_comp,hι,F.map_id]
  · intro i j hij
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← F.map_comp,hπ i j hij,F.map_zero]
  simp only [Category.assoc,← F.map_comp_assoc,← Preadditive.comp_sum,← Preadditive.sum_comp,
    ← F.map_sum,he,F.map_id,Category.id_comp,Iso.hom_inv_id]

end
end Upq
end
