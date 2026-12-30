import Upq.CrossRaising
import Upq.MarkedComparison

/-! # The pair of lowering maps on the two weight spaces -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Interlacing
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {E : Type} [AddCommGroup E] [Module ℂ E]

def colL : E →ₗ[ℂ] Double E := column 1 0
def colR : E →ₗ[ℂ] Double E := column 0 1
@[simp] theorem first_colL (z : E) : first (colL z) = z := rfl
@[simp] theorem last_colL (z : E) : last (colL z) = 0 := rfl
@[simp] theorem first_colR (z : E) : first (colR z) = 0 := rfl
@[simp] theorem last_colR (z : E) : last (colR z) = z := rfl

theorem double_induction {P : Double (V ⊗[ℂ] W) → Prop}
    (hz : P 0) (ha : ∀ z w, P z → P w → P (z+w))
    (hl : ∀ v w, P (colL (v ⊗ₜ[ℂ] w))) (hr : ∀ v w, P (colR (v ⊗ₜ[ℂ] w)))
    (x : Double (V ⊗[ℂ] W)) : P x := by
  have h (f : V ⊗[ℂ] W →ₗ[ℂ] Double (V ⊗[ℂ] W)) (hf : ∀ v w, P (f (v ⊗ₜ[ℂ] w)))
      (z : V ⊗[ℂ] W) : P (f z) := by
    induction z using TensorProduct.induction_on with
    | zero => rwa [map_zero]
    | add z w h₁ h₂ => rw [map_add]; exact ha _ _ h₁ h₂
    | tmul v w => exact hf v w
  have he : x = colL (first x) + colR (last x) := by apply double_ext <;> simp
  rw [he]
  exact ha _ _ (h colL hl _) (h colR hr _)

end Upq.Interlacing

namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} (F : JointFace S L N M c) (A : Order n)

def lowerL : S.Z A L N →ₗ[ℂ] M.V :=
  TensorProduct.lift (F.twoL.compl₁₂ ((S.L A).coeff L).subtype ((S.R A).coeff N).subtype)
def lowerR : S.Z A L N →ₗ[ℂ] M.V :=
  TensorProduct.lift (F.twoR.compl₁₂ ((S.L A).coeff L).subtype ((S.R A).coeff N).subtype)
def Φ : Double (S.Z A L N) →ₗ[ℂ] M.V := F.lowerL A ∘ₗ first + F.lowerR A ∘ₗ last

variable {A}
theorem lowerL_pure (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.lowerL A (p ⊗ₜ[ℂ] q) = F.twoL p.val q.val := by rw [lowerL,TensorProduct.lift.tmul]; rfl
theorem lowerR_pure (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.lowerR A (p ⊗ₜ[ℂ] q) = F.twoR p.val q.val := by rw [lowerR,TensorProduct.lift.tmul]; rfl
theorem Φ_apply (z : Double (S.Z A L N)) :
    F.Φ A z = F.lowerL A (first z) + F.lowerR A (last z) := rfl
theorem Φ_left (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.Φ A (colL (p ⊗ₜ[ℂ] q)) = F.twoL p.val q.val := by
  rw [Φ_apply,first_colL,last_colL,map_zero,add_zero,lowerL_pure]
theorem Φ_right (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.Φ A (colR (p ⊗ₜ[ℂ] q)) = F.twoR p.val q.val := by
  rw [Φ_apply,first_colR,last_colR,map_zero,zero_add,lowerR_pure]
theorem Φ_direct (p : (S.L A).coeff L) (q : (S.R A).coeff N) :
    F.Φ A (direct (p ⊗ₜ[ℂ] q)) = -F.twoL p.val q.val + F.twoR p.val q.val := by
  rw [Φ_apply,first_direct,last_direct,map_neg,lowerL_pure,lowerR_pure]

end Upq.Angular.JointFace
