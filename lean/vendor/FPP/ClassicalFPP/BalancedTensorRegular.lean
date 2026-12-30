import Mathlib.Algebra.Algebra.Bilinear
import ClassicalFPP.BalancedTensorAdjunction
import Mathlib.Data.Finset.Lattice.Basic

noncomputable section

namespace ClassicalFPP.BalancedTensor

section Postcompose

variable {R X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  (b : R → Module.End ℂ X) (c : R → Module.End ℂ Y) (d : R → Module.End ℂ Z)
  (E : Y ≃ₗ[ℂ] Z) (h : ∀ r y, d r (E y) = E (c r y))

/-- Postcomposition by an equivariant linear equivalence induces an equivalence on intertwiners. -/
def intertwinerPostcomp : intertwiners b c ≃ₗ[ℂ] intertwiners b d where
  toFun f := ⟨E.toLinearMap.comp f.val, fun r x ↦
    (congrArg E (f.property r x)).trans (h r (f.val x)).symm⟩
  invFun f := ⟨E.symm.toLinearMap.comp f.val, fun r x ↦ by
    apply E.injective
    change E (E.symm (f.val (b r x))) = E (c r (E.symm (f.val x)))
    rw [E.apply_symm_apply, ← h, E.apply_symm_apply]
    exact f.property r x⟩
  left_inv f := Subtype.ext (LinearMap.ext fun _ ↦ E.symm_apply_apply _)
  right_inv f := Subtype.ext (LinearMap.ext fun _ ↦ E.apply_symm_apply _)
  map_add' f g := Subtype.ext (LinearMap.ext fun x ↦ map_add E (f.val x) (g.val x))
  map_smul' z f := Subtype.ext (LinearMap.ext fun x ↦ map_smul E z (f.val x))

end Postcompose


variable {A V I : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [AddCommGroup V] [Module ℂ V]

local notation "L" => NonUnitalAlgHom.lmul ℂ A

/-- A vector determines the equivariant map from the regular module by applying the action. -/
def regularMap (a : A →ₙₐ[ℂ] Module.End ℂ V) : V →ₗ[ℂ] intertwiners L a where
  toFun v :=
    ⟨{ toFun := fun k ↦ a k v
       map_add' := fun x y ↦ LinearMap.congr_fun (map_add a x y) v
       map_smul' := fun z x ↦ LinearMap.congr_fun (map_smul a z x) v },
      fun x y ↦ LinearMap.congr_fun (map_mul a x y) v⟩
  map_add' v w := Subtype.ext (LinearMap.ext fun x ↦ map_add (a x) v w)
  map_smul' z v := Subtype.ext (LinearMap.ext fun x ↦ map_smul (a x) z v)

variable [DecidableEq I] (a : A →ₙₐ[ℂ] Module.End ℂ V) (unit : Finset I → A)
  (hA : ∀ k, ∃ s, ∀ t, s ⊆ t → k * unit t = k)

include hA in
private theorem regularMap_eval (s : Finset I) (hs : ∀ v, a (unit s) v = v)
    (f : intertwiners L a) : regularMap a (f.val (unit s)) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  change a k (f.val (unit s)) = f.val k
  obtain ⟨t, ht⟩ := hA k
  obtain ⟨w, hw⟩ := hA (unit s)
  let p := unit (t ∪ w)
  have hk : k * p = k := ht _ Finset.subset_union_left
  have he : unit s * p = unit s := hw _ Finset.subset_union_right
  have hf (x y : A) : f.val (x * y) = a x (f.val y) := f.property x y
  have hv : f.val (unit s) = f.val p := (congrArg f.val he).symm.trans
    ((hf (unit s) p).trans (hs _))
  exact (congrArg (a k) hv).trans ((hf k p).symm.trans (congrArg f.val hk))

/-- If one local identity fixes the whole module, equivariant maps from the regular
module are identified with vectors by evaluation on that identity. -/
def regularHomEquiv (hV : ∃ s, ∀ v, a (unit s) v = v) : V ≃ₗ[ℂ] intertwiners L a where
  toFun := regularMap a
  invFun f := f.val (unit hV.choose)
  left_inv v := hV.choose_spec v
  right_inv := regularMap_eval a unit hA hV.choose hV.choose_spec
  map_add' := (regularMap a).map_add
  map_smul' := (regularMap a).map_smul

@[simp] theorem regularHomEquiv_apply (hV : ∃ s, ∀ v, a (unit s) v = v) (v : V) :
    regularHomEquiv a unit hA hV v = regularMap a v := rfl


include hA in
/-- Every regular-module homomorphism agrees with a vector on any prescribed
finite set of arguments. -/
theorem exists_regularMap_eq_on_finset (f : intertwiners L a) (s : Finset A) :
    ∃ v : V, ∀ k ∈ s, (regularMap a v).val k = f.val k := by
  classical
  choose support hs using hA
  let t := s.biUnion support
  refine ⟨f.val (unit t), fun k hk ↦ ?_⟩
  have hkt : k * unit t = k :=
    hs k t (fun i hi ↦ Finset.mem_biUnion.mpr ⟨k, hk, hi⟩)
  exact (f.property k (unit t)).symm.trans (congrArg f.val hkt)

end ClassicalFPP.BalancedTensor


