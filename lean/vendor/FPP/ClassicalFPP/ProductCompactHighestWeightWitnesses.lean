import ClassicalFPP.ProductCompactPositiveRoots
import ClassicalFPP.ProductTensorEigenvectors

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The tensor operator associated to two linear operator-valued maps on
the factor compact Lie algebras, transported to the original product. -/
def productCompactTensorOperator (a : P.k →ₗ[ℂ] Module.End ℂ U)
    (b : Q.k →ₗ[ℂ] Module.End ℂ V) (x : (productCartanPair P Q).k) :
    Module.End ℂ (U ⊗[ℂ] V) :=
  TensorProduct.map (a (productCompactLieEquiv P Q x).1) (LinearMap.id : V →ₗ[ℂ] V) +
    TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (b (productCompactLieEquiv P Q x).2)

variable (H : LieSubalgebra ℂ P.k) (J : LieSubalgebra ℂ Q.k)
  [H.IsCartanSubalgebra] [J.IsCartanSubalgebra] [Nontrivial U] [Nontrivial V]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The highest-weight witness equations for the original product compact
Cartan and its positive root subalgebra hold precisely when the two factor
witness equations hold. No uniqueness of highest weights is assumed. -/
theorem exists_productCompactHighestWeightWitness_iff
    (H₀ : H) (J₀ : J) (a : P.k →ₗ[ℂ] Module.End ℂ U)
    (b : Q.k →ₗ[ℂ] Module.End ℂ V) (μ : Module.Dual ℂ H) (ν : Module.Dual ℂ J) :
    (∃ z : U ⊗[ℂ] V, z ≠ 0 ∧
      (∀ T : productCompactCartan P Q H J,
        productCompactTensorOperator P Q a b T.val z =
          productCompactWeightEquiv P Q H J (μ, ν) T • z) ∧
      ∀ Y : positiveRootSubalgebra (productCompactCartan P Q H J)
          ((productCompactCartanEquiv P Q H J).symm (H₀, J₀)),
        productCompactTensorOperator P Q a b Y.val z = 0) ↔
      (∃ v : U, v ≠ 0 ∧ (∀ T : H, a T.val v = μ T • v) ∧
        ∀ Y : positiveRootSubalgebra H H₀, a Y.val v = 0) ∧
      (∃ w : V, w ≠ 0 ∧ (∀ T : J, b T.val w = ν T • w) ∧
        ∀ Y : positiveRootSubalgebra J J₀, b Y.val w = 0) := by
  let E := productCompactLieEquiv P Q
  let F := productCompactCartanEquiv P Q H J
  let W := productCompactWeightEquiv P Q H J
  let N₁ := positiveRootSubalgebra H H₀
  let N₂ := positiveRootSubalgebra J J₀
  let N := positiveRootSubalgebra (productCompactCartan P Q H J) (F.symm (H₀, J₀))
  let r := productCompactTensorOperator P Q a b
  have hn (x : (productCartanPair P Q).k) :
      x ∈ N ↔ (E x).1 ∈ N₁ ∧ (E x).2 ∈ N₂ := by
    change x ∈ N.toSubmodule ↔ _
    rw [productCompactPositiveRootSubalgebra P Q H J H₀ J₀]
    rfl
  have hl (x : P.k) : r (E.symm (x, 0)) =
      TensorProduct.map (a x) (LinearMap.id : V →ₗ[ℂ] V) := by
    change TensorProduct.map (a (E (E.symm (x, 0))).1) LinearMap.id +
      TensorProduct.map LinearMap.id (b (E (E.symm (x, 0))).2) = _
    rw [E.apply_symm_apply, b.map_zero, TensorProduct.map_zero_right, add_zero]
  have hr (y : Q.k) : r (E.symm (0, y)) =
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (b y) := by
    change TensorProduct.map (a (E (E.symm (0, y))).1) LinearMap.id +
      TensorProduct.map LinearMap.id (b (E (E.symm (0, y))).2) = _
    rw [E.apply_symm_apply, a.map_zero, TensorProduct.map_zero_left, zero_add]
  have hc (x : H) (y : J) : (F.symm (x, y)).val = E.symm (x.val, y.val) := by
    apply E.injective
    change E (F.symm (x, y)).val = E (E.symm (x.val, y.val))
    rw [E.apply_symm_apply]
    have he := productCompactCartanEquiv_apply P Q H J (F.symm (x, y))
    change ((F (F.symm (x, y))).1.val, (F (F.symm (x, y))).2.val) = _ at he
    rw [F.apply_symm_apply] at he
    exact he.symm
  have hw (x : H) (y : J) : W (μ, ν) (F.symm (x, y)) = μ x + ν y := by
    change μ (F (F.symm (x, y))).1 + ν (F (F.symm (x, y))).2 = _
    rw [F.apply_symm_apply]
  have he := exists_externalTensor_commonEigenvector_iff
    (fun i : H ⊕ N₁ => Sum.elim (fun x : H => a x.val) (fun y : N₁ => a y.val) i)
    (fun i : J ⊕ N₂ => Sum.elim (fun x : J => b x.val) (fun y : N₂ => b y.val) i)
    (Sum.elim μ (fun _ : N₁ => (0 : ℂ))) (Sum.elim ν (fun _ : N₂ => (0 : ℂ)))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, zero_smul] at he
  rw [← he]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  constructor
  · rintro ⟨ht, hy⟩
    refine ⟨⟨fun x => ?_, fun y => ?_⟩, ⟨fun x => ?_, fun y => ?_⟩⟩
    · have hx := ht (F.symm (x, 0))
      change r (F.symm (x, 0)).val z = W (μ, ν) (F.symm (x, 0)) • z at hx
      simp only [hc, ZeroMemClass.coe_zero, hl, hw, ν.map_zero, add_zero] at hx
      exact hx
    · have hm : E.symm (y.val, 0) ∈ N := (hn _).mpr (by
        rw [E.apply_symm_apply]
        exact ⟨y.property, N₂.zero_mem⟩)
      have hx := hy ⟨E.symm (y.val, 0), hm⟩
      change r (E.symm (y.val, 0)) z = 0 at hx
      rw [hl] at hx
      exact hx
    · have hx := ht (F.symm (0, x))
      change r (F.symm (0, x)).val z = W (μ, ν) (F.symm (0, x)) • z at hx
      simp only [hc, ZeroMemClass.coe_zero, hr, hw, μ.map_zero, zero_add] at hx
      exact hx
    · have hm : E.symm (0, y.val) ∈ N := (hn _).mpr (by
        rw [E.apply_symm_apply]
        exact ⟨N₁.zero_mem, y.property⟩)
      have hx := hy ⟨E.symm (0, y.val), hm⟩
      change r (E.symm (0, y.val)) z = 0 at hx
      rw [hr] at hx
      exact hx
  · rintro ⟨⟨ht₁, hn₁⟩, ⟨ht₂, hn₂⟩⟩
    constructor
    · intro T
      have hcT := (productCompactCartanEquiv_apply P Q H J T).symm
      change E T.val = ((F T).1.val, (F T).2.val) at hcT
      change TensorProduct.map (a (E T.val).1) LinearMap.id z +
        TensorProduct.map LinearMap.id (b (E T.val).2) z =
          (μ (F T).1 + ν (F T).2) • z
      rw [hcT, ht₁ (F T).1, ht₂ (F T).2, add_smul]
    · intro Y
      have hy := (hn Y.val).mp Y.property
      change TensorProduct.map (a (E Y.val).1) LinearMap.id z +
        TensorProduct.map LinearMap.id (b (E Y.val).2) z = 0
      rw [hn₁ ⟨(E Y.val).1, hy.1⟩, hn₂ ⟨(E Y.val).2, hy.2⟩, add_zero]

end ClassicalFPP
