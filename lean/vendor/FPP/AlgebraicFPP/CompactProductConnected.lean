import AlgebraicFPP.TangentCover
import ClassicalFPP.ProductCoordinateTangentEquiv
import ClassicalFPP.CanonicalProductPair

/-! Products of connected compact algebraic groups. Connectedness
is proved by restricting an idempotent to the two families of
slices through a point. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 3000
set_option quotPrecheck false

namespace ClassicalFPP

private theorem tensor_points {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B]
    (hA : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hB : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (x : A ⊗[ℂ] B) (hx : x * x = x) (p q : A ⊗[ℂ] B →ₐ[ℂ] ℂ) : p x = q x := by
  let l := (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B)
  let r := (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B)
  let u := Algebra.TensorProduct.lift (AlgHom.id ℂ A)
    ((Algebra.ofId ℂ A).comp (p.comp r)) (fun _ _ ↦ Commute.all ..)
  let v := Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp (q.comp l))
    (AlgHom.id ℂ B) (fun _ _ ↦ Commute.all ..)
  have hu (t : A ⊗[ℂ] B) : (p.comp l) (u t) = p t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      change p (l (a * algebraMap ℂ A (p (r b)))) = p (a ⊗ₜ[ℂ] b)
      rw [map_mul,l.commutes,map_mul,p.commutes,Algebra.algebraMap_self_apply,← map_mul]
      change p ((a ⊗ₜ[ℂ] (1 : B)) * ((1 : A) ⊗ₜ[ℂ] b)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have hv (t : A ⊗[ℂ] B) : (q.comp r) (v t) = q t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      change q (r (algebraMap ℂ B (q (l a)) * b)) = q (a ⊗ₜ[ℂ] b)
      rw [map_mul,r.commutes,map_mul,q.commutes,Algebra.algebraMap_self_apply,← map_mul]
      change q ((a ⊗ₜ[ℂ] (1 : B)) * ((1 : A) ⊗ₜ[ℂ] b)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have hm (t : A ⊗[ℂ] B) : (q.comp l) (u t) = (p.comp r) (v t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      change (q.comp l) (a * algebraMap ℂ A ((p.comp r) b)) =
        (p.comp r) (algebraMap ℂ B ((q.comp l) a) * b)
      rw [map_mul,map_mul,(q.comp l).commutes,(p.comp r).commutes]
      rfl
  have h₁ := hA (u x) (by rw [← map_mul,hx])
  have h₂ := hB (v x) (by rw [← map_mul,hx])
  calc
    p x = (p.comp l) (u x) := (hu _).symm
    _ = (q.comp l) (u x) := by rcases h₁ with h|h <;> simp [h]
    _ = (p.comp r) (v x) := hm _
    _ = (q.comp r) (v x) := by rcases h₂ with h|h <;> simp [h]
    _ = q x := hv _

variable {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)

theorem product_connected (h : AlgebraicPointsSeparate (Bprod))
    (h₁ : ∀ e : ℂ ⊗[ℝ] A₁, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1) :
    ∀ e : Bprod, e * e = e → e = 0 ∨ e = 1 := by
  intro e he
  let E := productCoordinateTensorEquiv A₁ A₂
  let q := Bialgebra.counitAlgHom ℂ (Bprod)
  have hq (p : Bprod →ₐ[ℂ] ℂ) : p e = q e := by
    have ht := tensor_points h₁ h₂ (E.symm e) (by rw [← map_mul,he])
      (p.comp E.toAlgHom) (q.comp E.toAlgHom)
    simpa only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply] using ht
  have hs : q e * (q e - 1) = 0 := by rw [mul_sub,mul_one,← map_mul,he,sub_self]
  rcases mul_eq_zero.mp hs with h0|h1
  · exact .inl (h _ _ fun p ↦ (hq p).trans (h0.trans (map_zero p).symm))
  exact .inr (h _ _ fun p ↦ (hq p).trans ((sub_eq_zero.mp h1).trans (map_one p).symm))

theorem product_inclusion_injective
    {g₁ g₂ : Type} [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂}
    (h₁ : Function.Injective P₁.inclusion) (h₂ : Function.Injective P₂.inclusion) :
    Function.Injective (productPairCoordinates P₁ P₂).inclusion := by
  intro Y Z he
  apply (productCoordinateTangentEquiv A₁ A₂).injective
  exact Prod.ext (h₁ (congrArg Prod.fst he)) (h₂ (congrArg Prod.snd he))

end ClassicalFPP
