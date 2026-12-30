import ClassicalFPP.BalancedTensorAdjunction
import Mathlib.Algebra.Algebra.Bilinear

noncomputable section

namespace ClassicalFPP.BalancedTensor

variable {A I V : Type*} [DecidableEq I] [NonUnitalRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [AddCommGroup V] [Module ℂ V]
  (a : A →ₙₐ[ℂ] Module.End ℂ V) (e : Finset I → A)

local notation "RHom" => intertwiners (NonUnitalAlgHom.lmul ℂ A) a

/-- The completion of a module with respect to a directed family of local identities. -/
def localUnitCompletion : Submodule ℂ (Finset I → V) where
  carrier := { v | ∀ s t, s ⊆ t → a (e s) (v t) = v s }
  zero_mem' s t _ := map_zero (a (e s))
  add_mem' h k s t hst := by
    change a (e s) (_ + _) = _ + _
    rw [map_add, h s t hst, k s t hst]
  smul_mem' c v h s t hst := by
    change a (e s) (c • _) = c • _
    rw [map_smul, h s t hst]

abbrev LocalUnitCompleted := (localUnitCompletion a e : Type _)

local notation "Comp" => LocalUnitCompleted a e

variable (he : ∀ s t, s ⊆ t → e s * e t = e s)
  (hA : ∀ k : A, ∃ s, ∀ t, s ⊆ t → k * e t = k)

private theorem apply_mul (k l : A) (v : V) : a (k * l) v = a k (a l v) :=
  LinearMap.congr_fun (map_mul a k l) v

/-- Evaluation of a homomorphism from the left regular module at its local identities. -/
def regularLocalEvaluation : RHom →ₗ[ℂ] Comp where
  toFun f := ⟨fun s ↦ f.val (e s), fun s t hst ↦ (f.property (e s) (e t)).symm.trans (congrArg f.val (he s t hst))⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def extendValue (v : Comp) (k : A) : V := a k (v.val (hA k).choose)

private theorem extendValue_eq (v : Comp) (k : A) (s : Finset I) (hs : k * e s = k) :
    extendValue a e hA v k = a k (v.val s) := by
  let t := (hA k).choose
  let w := t ∪ s
  have h₁ : a (e t) (v.val w) = v.val t := v.property t w Finset.subset_union_left
  have h₂ : a (e s) (v.val w) = v.val s := v.property s w Finset.subset_union_right
  change a k (v.val t) = a k (v.val s)
  rw [← h₁, ← h₂, ← apply_mul, ← apply_mul, hs, (hA k).choose_spec t (Finset.Subset.refl t)]

private def extendMap (v : Comp) : A →ₗ[ℂ] V where
  toFun := extendValue a e hA v
  map_add' k l := by
    let s := (hA k).choose ∪ (hA l).choose
    have hk := (hA k).choose_spec s Finset.subset_union_left
    have hl := (hA l).choose_spec s Finset.subset_union_right
    have hkl : (k + l) * e s = k + l := by rw [add_mul, hk, hl]
    rw [extendValue_eq a e hA v (k + l) s hkl, extendValue_eq a e hA v k s hk,
      extendValue_eq a e hA v l s hl, map_add, LinearMap.add_apply]
  map_smul' c k := by
    let s := (hA k).choose
    have hk := (hA k).choose_spec s (Finset.Subset.refl s)
    have hck : (c • k) * e s = c • k := by rw [smul_mul_assoc, hk]
    change extendValue a e hA v (c • k) = c • extendValue a e hA v k
    rw [extendValue_eq a e hA v _ s hck, extendValue_eq a e hA v k s hk, map_smul, LinearMap.smul_apply]

/-- A compatible family determines a unique homomorphism from the left regular module. -/
def regularLocalExtension : Comp →ₗ[ℂ] RHom where
  toFun v := ⟨extendMap a e hA v, fun k l ↦ by
    let s := (hA l).choose
    have hl := (hA l).choose_spec s (Finset.Subset.refl s)
    have hkl : (k * l) * e s = k * l := by rw [mul_assoc, hl]
    change extendValue a e hA v (k * l) = a k (extendValue a e hA v l)
    rw [extendValue_eq a e hA v (k * l) s hkl, extendValue_eq a e hA v l s hl, apply_mul]⟩
  map_add' v w := Subtype.ext (LinearMap.ext fun k ↦ map_add (a k) (v.val _) (w.val _))
  map_smul' c v := Subtype.ext (LinearMap.ext fun k ↦ map_smul (a k) c (v.val _))

theorem regularLocalExtension_apply (v : Comp) (k : A) (s : Finset I) (hs : k * e s = k) :
    (regularLocalExtension a e hA v).val k = a k (v.val s) :=
  extendValue_eq a e hA v k s hs

theorem regularLocalEvaluation_comp_extension (v : Comp) :
    regularLocalEvaluation a e he (regularLocalExtension a e hA v) = v := by
  apply Subtype.ext
  funext s
  change (regularLocalExtension a e hA v).val (e s) = v.val s
  exact (regularLocalExtension_apply a e hA v (e s) s (he s s (Finset.Subset.refl s))).trans
    (v.property s s (Finset.Subset.refl s))

theorem regularLocalExtension_comp_evaluation (f : RHom) :
    regularLocalExtension a e hA (regularLocalEvaluation a e he f) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  let s := (hA k).choose
  have hs := (hA k).choose_spec s (Finset.Subset.refl s)
  exact (regularLocalExtension_apply a e hA (regularLocalEvaluation a e he f) k s hs).trans
    ((f.property k (e s)).symm.trans (congrArg f.val hs))

/-- Regular-module homomorphisms realize the completion indexed by the local identities. -/
def regularLocalCompletionEquiv : RHom ≃ₗ[ℂ] Comp where
  __ := regularLocalEvaluation a e he
  invFun := regularLocalExtension a e hA
  left_inv := regularLocalExtension_comp_evaluation a e he hA
  right_inv := regularLocalEvaluation_comp_extension a e he hA

end ClassicalFPP.BalancedTensor

