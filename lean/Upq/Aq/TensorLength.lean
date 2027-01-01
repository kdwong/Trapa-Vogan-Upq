import Upq.Aq.TensorExact
import Upq.Aq.SimpleTensor
import Upq.Aq.CenteredClass

/-! # Composition series on the factors imply finite length on the Levi -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Function
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Factors
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {F : Factors P} {Y : F.Modules}

private theorem zero_factor (i) (h : Subsingleton (Y i).V) :
    Operators.FiniteLength (F.tensorUnits Y) := by
  have z (x : F.Tensor Y) : x = 0 := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [(PiTensorProduct.tprod ℂ).map_coord_zero i (h.elim (v i) 0),smul_zero]
    | add x y hx hy => rw [hx,hy,add_zero]
  have : Subsingleton (F.Tensor Y) := ⟨fun x y ↦ (z x).trans (z y).symm⟩
  let _ := Operators.action (F.tensorUnits Y)
  exact IsFiniteLength.of_subsingleton

private theorem extend (i) {N U : Representations.{0} (F.K i).pair}
    (f : N ⟶ Y i) (g : Y i ⟶ U) (hf : Injective (linearMap f)) (hg : Surjective (linearMap g))
    (he : LinearMap.range (linearMap f) = LinearMap.ker (linearMap g))
    (ha : Operators.FiniteLength (F.tensorUnits (update Y i N)))
    (hc : Operators.FiniteLength (F.tensorUnits (update Y i U))) :
    Operators.FiniteLength (F.tensorUnits Y) := by
  have aux (j) : ∃ (a : update Y i N j ⟶ Y j) (b : Y j ⟶ update Y i U j),
      Injective (linearMap a) ∧ Surjective (linearMap b) ∧
      (j = i → LinearMap.range (linearMap a) = LinearMap.ker (linearMap b)) ∧
      (j ≠ i → Surjective (linearMap a) ∧ Injective (linearMap b)) := by
    by_cases hj : j = i
    · subst j
      rw [update_self,update_self]
      exact ⟨f,g,hf,hg,fun _ ↦ he,fun h ↦ (h rfl).elim⟩
    rw [update_of_ne hj,update_of_ne hj]
    exact ⟨𝟙 _,𝟙 _,injective_id,surjective_id,fun h ↦ (hj h).elim,
      fun _ ↦ ⟨surjective_id,injective_id⟩⟩
  choose a b h₁ h₂ h₃ h₄ using aux
  exact Operators.extension (tensor_hom a) (tensor_hom b)
    (Operators.tensor_exact i _ _ h₁ h₂ (h₃ i rfl) h₄) ha hc

private theorem tensor_length_aux (s : Finset (Fin I.length))
    (hs : ∀ i ∈ s, ∃ A, Pf.Series (F.K i) (Y i) A)
    (hc : ∀ i ∉ s, (Y i).IsHarishChandra ∧ (Y i).IsIrreducible) :
    Operators.FiniteLength (F.tensorUnits Y) := by
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    exact tensor_simple (fun i ↦ (hc i (notMem_empty _)).1) (fun i ↦ (hc i (notMem_empty _)).2)
  | @insert i s hi ih =>
    have hsimple (T : Pf.SimpleObject (F.K i)) :
        Operators.FiniteLength (F.tensorUnits (update Y i T.val)) := by
      apply ih
      · intro j hj
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hs j (mem_insert_of_mem hj)
      intro j hj
      by_cases h : j = i
      · subst j; rw [update_self]; exact T.property
      rw [update_of_ne h]
      exact hc j (fun e ↦ (mem_insert.mp e).elim h hj)
    have all {X A} (h : Pf.Series (F.K i) X A) :
        Operators.FiniteLength (F.tensorUnits (update Y i X)) := by
      induction h with
      | nil h => exact zero_factor i (by rw [update_self]; exact h)
      | @cons X N A U f g hf hg he _ ih' =>
        have H {Y' : F.Modules} (hX : Y' i = X) (h' : ∀ T, update Y' i T = update Y i T) :
            Operators.FiniteLength (F.tensorUnits Y') := by
          subst X
          exact extend i f g hf hg he (by rw [h']; exact ih') (by rw [h']; exact hsimple U)
        exact H (Y' := update Y i X) (update_self ..) fun T ↦ update_idem ..
    obtain ⟨_,h⟩ := hs i (mem_insert_self ..)
    have H := all h
    rw [update_eq_self] at H
    exact H

theorem tensor_length (hs : ∀ i, ∃ A, Pf.Series (F.K i) (Y i) A) :
    Operators.FiniteLength (F.tensorUnits Y) :=
  tensor_length_aux univ (fun i _ ↦ hs i) (fun i h ↦ (h (mem_univ i)).elim)

end Upq.Aq.Blocks.Factors
end
