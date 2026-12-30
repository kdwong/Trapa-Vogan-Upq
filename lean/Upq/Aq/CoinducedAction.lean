import Upq.Aq.FrameAction
import Upq.Aq.Evaluation
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Reindexing the lower row by compact conjugation -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Rows
attribute [local instance] AlgHom.convGroup

variable (G : UnitaryPair p q)

def gl (τ : Equiv.Perm (Fin q)) : Matrix.GeneralLinearGroup (Fin q) ℂ :=
  MonoidHom.toHomUnits (Matrix.permMatrixHom (R := ℂ)) τ⁻¹

local notation "𝓘" => Fin (p+q)
variable (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))

def reorder : Equiv.Perm (𝓘) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

def permutation := G.coords.compact.points.symm (gl σ,gl τ)

theorem permutation_matrix :
    unitaryCoordinatePointMatrix G.coords (permutation G σ τ) = (reorder σ τ).permMatrix ℂ := by
  change G.coords.compactCoordinateMatrix.map (permutation G σ τ).ofConv = _
  rw [unitaryCompactCoordinateMatrix_eval,toConv_ofConv,permutation,
    MulEquiv.apply_symm_apply]
  change unitaryBlockDiagonal (σ.permMatrix ℂ) (τ.permMatrix ℂ) = _
  ext a b
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective a
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective b
  cases i <;> cases j <;>
    simp [reorder,unitaryBlockDiagonal,Matrix.fromBlocks,Equiv.Perm.permMatrix,
      Pi.single_apply,eq_comm,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]

theorem permutation_inverse : (permutation G σ τ)⁻¹ = permutation G σ⁻¹ τ⁻¹ := by
  apply G.coords.compact.points.injective
  rw [map_inv G.coords.compact.points (permutation G σ τ)]
  simp only [permutation,MulEquiv.apply_symm_apply,Prod.inv_mk]
  rfl

end Rows

namespace LowerPermutation
open Rows
attribute [local instance] AlgHom.convGroup
variable (G : UnitaryPair p q) (τ : Equiv.Perm (Fin q))

abbrev point := permutation G 1 τ

abbrev index (p : ℕ) := Equiv.sumCongr (Equiv.refl (Fin p)) τ

theorem conjugation (i j : Index p q) :
    atPoint (point G τ⁻¹).ofConv G.pair.adjoint (G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)) =
      G.coords.generatorUnit (finSumFinEquiv (index τ p i)) (finSumFinEquiv (index τ p j)) := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (atPoint _ _ _) = G.coords.lie (G.coords.generatorUnit _ _)
  rw [MatrixPair.adjoint,G.coords.lie_generatorUnit,G.coords.lie_generatorUnit,
    point,permutation_inverse,inv_one,inv_inv,permutation_matrix,permutation_matrix]
  have he : reorder (1 : Equiv.Perm (Fin p)) τ⁻¹ = (reorder (1 : Equiv.Perm (Fin p)) τ).symm := rfl
  rw [he,Equiv.Perm.permMatrix,Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.single_apply,id_eq,
    Equiv.eq_symm_apply]
  simp [reorder,index]

def equiv (X : Representations.{0} G.pair) : X.V ≃ₗ[ℂ] X.V :=
  LinearMap.GeneralLinearGroup.toLinearEquiv ((pointRepresentation X.coaction).asGroupHom (point G τ⁻¹))

def operator (X : Representations.{0} G.pair) := atPoint (point G τ⁻¹).ofConv X.coaction

theorem units (X : Representations.{0} G.pair) (i j : Index p q) (v : X.V) :
    operator G τ X (G.units X i j v) =
      G.units X (index τ p i) (index τ p j) (operator G τ X v) := by
  change atPoint (point G τ⁻¹).ofConv X.coaction
    (X.action (G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)) v) = _
  rw [X.atPoint_action,conjugation]
  rfl

end LowerPermutation

namespace Relative

section
/-! ## Ordering the coordinates of an upper enlargement -/

open Rows
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {d : Layout (frame p q m 0 e hn hm) (p+2*m) q}
  (s : Middle e hn hm d)


/-- A choice of the two exterior coordinate orders, the middle order
prescribed by the inducing representation, and its lower permutation. -/
structure Sorting where
  order : (Fin m ⊕ Fin p ⊕ Fin m) ≃ Fin (p+2*m)
  τ : Equiv.Perm (Fin q)
  left : ∀ a, (d.block (first q (order (.inl a)))).val = 0
  mid : ∀ i, s.idx (first q i) = first q (order (.inr (.inl i)))
  right : ∀ a, (d.block (first q (order (.inr (.inr a))))).val = 2
  bot : ∀ i, s.idx (second p i) = second (p+2*m) (τ i)

theorem Sorting.bot_mid (r : Sorting s) (j : Fin q) :
    (d.block (second (p+2*m) j)).val = 1 := by
  obtain ⟨i,rfl⟩ := r.τ.surjective j
  rw [← r.bot,s.member_val]

theorem Sorting.exists : Nonempty (Sorting s) := by
  have h₀ (i : Fin p) : ∃ j, first q j = s.idx (first q i) :=
    first_range.mpr ((s.rows _).mpr (first_lt _))
  have h₁ (i : Fin q) : ∃ j, second (p+2*m) j = s.idx (second p i) :=
    second_range.mpr (le_of_not_gt fun h ↦ not_lt.mpr (le_second i) ((s.rows _).mp h))
  choose f hf using h₀
  choose g hg using h₁
  have hf' : Function.Injective f := fun i j h ↦ Sum.inl.inj (finSumFinEquiv.injective
    (s.idx.injective ((hf i).symm.trans ((congrArg (first q) h).trans (hf j)))))
  have hg' : Function.Injective g := fun i j h ↦ Sum.inr.inj (finSumFinEquiv.injective
    (s.idx.injective ((hg i).symm.trans ((congrArg (second (p+2*m)) h).trans (hg j)))))
  let l : Fin (frame p q m 0 e hn hm).length := ⟨0,by simp [frame]⟩
  let r : Fin (frame p q m 0 e hn hm).length := ⟨2,by simp [frame]⟩
  let a := Middle.axes d.top l (d.top_count l)
  let b := Middle.axes d.top r (d.top_count r)
  have hl (i : Fin m) : (d.block (first q (a i).val)).val = 0 := by
    simp [Layout.block,first,(a i).property,l]
  have hr (i : Fin m) : (d.block (first q (b i).val)).val = 2 := by
    simp [Layout.block,first,(b i).property,r]
  have hmid (i) : (d.block (first q (f i))).val = 1 := by rw [hf,s.member_val]
  let F : Fin m ⊕ Fin p ⊕ Fin m → _ := Sum.elim (Subtype.val ∘ a) (Sum.elim f (Subtype.val ∘ b))
  let label := fun i ↦ (d.block (first q i)).val
  have hi : Function.Injective F := by
    refine (Subtype.val_injective.comp a.injective).sumElim
      (hf'.sumElim (Subtype.val_injective.comp b.injective) ?_) ?_
    · exact fun i j h ↦ (by decide : 1 ≠ (2:ℕ)) ((hmid i).symm.trans ((congrArg label h).trans (hr j)))
    · rintro i (j | j) h
      · exact (by decide : 0 ≠ (1:ℕ)) ((hl i).symm.trans ((congrArg label h).trans (hmid j)))
      · exact (by decide : 0 ≠ (2:ℕ)) ((hl i).symm.trans ((congrArg label h).trans (hr j)))
  have hbij := (Fintype.bijective_iff_injective_and_card F).mpr ⟨hi,by simp; omega⟩
  have hg₂ := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg',rfl⟩
  exact ⟨Equiv.ofBijective F hbij,Equiv.ofBijective g hg₂,hl,fun i ↦ (hf i).symm,
    hr,fun i ↦ (hg i).symm⟩
end

section
/-! ## Evaluation of the normalized coinduced module for upper enlargement -/

open Rows UniversalEnvelopingAlgebra
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  (C : ProductCoordinates X Z) (r : Sorting C.s)

abbrev enveloping (V : Representations.{0} P.N.ambientPair) :
    UEA (p+2*m) q →ₐ[ℂ] Module.End ℂ V.V :=
  UniversalEnvelopingAlgebra.lift ℂ (V.action.comp H.coords.lie.symm.toLieHom)

namespace ProductCoordinates

local notation "ρ" => enveloping (P.N.normalizedCoinductionFunctor.obj Z)

theorem units (a b : Index (p+2*m) q) :
    Kernel.units ρ a b =
      (P.N.normalizedCoinductionFunctor.obj Z).action (H.coords.generatorUnit (finSumFinEquiv a) (finSumFinEquiv b)) :=
  lift_ι_apply ℂ _ _

def evaluated : (P.N.normalizedCoinductionFunctor.obj Z).V →ₗ[ℂ] X.V :=
  (LowerPermutation.operator G r.τ X).comp C.eval

theorem left (k : Fin m) (j : Fin q) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r (Kernel.units ρ (.inl (r.order (.inl k))) (.inr j) v) = 0 := by
  have h : P.layout.block (first q (r.order (.inl k))) <
      P.layout.block (second (p+2*m) j) := by
    rw [Fin.lt_def,r.left,r.bot_mid]
    decide
  rw [units]
  exact (congrArg (LowerPermutation.operator G r.τ X) (C.eval_zero h v)).trans (map_zero _)

theorem right (k : Fin m) (i : Fin q) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r (Kernel.units ρ (.inr i) (.inl (r.order (.inr (.inr k)))) v) = 0 := by
  have h : P.layout.block (second (p+2*m) i) <
      P.layout.block (first q (r.order (.inr (.inr k)))) := by
    rw [Fin.lt_def,r.right,r.bot_mid]
    decide
  rw [units]
  exact (congrArg (LowerPermutation.operator G r.τ X) (C.eval_zero h v)).trans (map_zero _)

theorem scalar (k : Fin m) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r (Kernel.units ρ (.inl (r.order (.inl k))) (.inl (r.order (.inl k))) v) =
      ((e:ℂ) + p + q + m) • C.evaluated r v := by
  have ht := C.eval_outer _ (show (P.layout.block (first q (r.order (.inl k)))).val ≠ 1 by
    rw [r.left]; decide) v
  obtain ⟨h₁,h₂⟩ := first_weight (P := P) _ (r.left k)
  rw [h₁,h₂] at ht
  simp only [Nat.cast_zero,add_zero,Int.cast_add,Int.cast_natCast,← add_assoc] at ht
  rw [units]
  exact (congrArg (LowerPermutation.operator G r.τ X) ht).trans (map_smul _ _ _)

theorem in_middle (i j : Index p q) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r ((P.N.normalizedCoinductionFunctor.obj Z).action (H.coords.generatorUnit
        (C.s.idx (finSumFinEquiv i)) (C.s.idx (finSumFinEquiv j))) v) =
      G.units X (LowerPermutation.index r.τ p i) (LowerPermutation.index r.τ p j)
        (C.evaluated r v) := by
  rw [evaluated,LinearMap.comp_apply,C.eval_middle]
  exact LowerPermutation.units G r.τ X i j (C.eval v)

def middleIndex (C : ProductCoordinates X Z) (r : Sorting C.s) : Index p q → Index (p+2*m) q :=
  Sum.map (fun i ↦ r.order (.inr (.inl i))) id

theorem sorted (i j : Index p q) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r (Kernel.units ρ (C.middleIndex r i) (C.middleIndex r j) v) =
      G.units X i j (C.evaluated r v) := by
  let σ := LowerPermutation.index r.τ p
  have h (i) : C.s.idx (finSumFinEquiv i) = finSumFinEquiv (C.middleIndex r (σ i)) := by
    cases i with
    | inl i => exact r.mid i
    | inr i => exact r.bot i
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  have he := C.in_middle r a b v
  rw [h,h] at he
  rw [units]
  exact he

def evaluation : Evaluation m e G X where
  I := (P.N.normalizedCoinductionFunctor.obj Z).V
  E := Kernel.units ρ
  bracket := Kernel.units_bracket _
  order := r.order
  ev := C.evaluated r
  left := C.left r
  right := C.right r
  scalar := C.scalar r
  lower i j := C.sorted r (.inr i) (.inr j)
  up k j := C.sorted r (.inl k) (.inr j)
  down i k := C.sorted r (.inr i) (.inl k)

end ProductCoordinates
end

end Relative

end Upq.Aq

end
