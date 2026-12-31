import Upq.Aq.DiagonalTensor
import Upq.Aq.RealInduced

/-! # Tensor adjunction for evaluation on the compact subgroup -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

open Representations TensorProduct

namespace Transfer
variable (T : Representations.{0} G.pair) [FiniteDimensional ℂ T.V]
local notation "Tᵛ" => finiteDualModule G.algebraic.separates T
local notation "𝔻" => Module.Dual ℂ T.V
local notation "𝔗" => ambientTensor T

/-- Evaluation of a tensor with the dual of a finite module. On the
ambient representation this is FPP's tensorDualEval. -/
def eval (V : Type) [AddCommGroup V] [Module ℂ V] : (V ⊗[ℂ] 𝔻) ≃ₗ[ℂ] (T.V →ₗ[ℂ] V) :=
  (TensorProduct.comm ℂ V 𝔻).trans (dualTensorHomEquiv ℂ T.V V)

theorem eval_tmul (v : V) (f : 𝔻) (t : T.V) : eval T V (v ⊗ₜ[ℂ] f) t = f t • v := by
  change dualTensorHom ℂ T.V V (TensorProduct.comm ℂ _ _ (v ⊗ₜ[ℂ] f)) t = _
  rw [TensorProduct.comm_tmul,dualTensorHom_apply]

theorem eval_map (A : V →ₗ[ℂ] U) (z : V ⊗[ℂ] 𝔻) (t : T.V) :
    eval T U (A.rTensor 𝔻 z) t = A (eval T V z t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul x y => rw [LinearMap.rTensor_tmul,eval_tmul,eval_tmul,map_smul]

abbrev dualUnits (a : Axial p q h) : Units q h 𝔻 := a.units G Tᵛ

theorem eval_action (a : Axial p q h) (i j) (z : V ⊗[ℂ] 𝔻) (t : T.V) :
    eval T V (together D (dualUnits T a) i j z) t =
      D i j (eval T V z t) - eval T V z (a.units G T i j t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy]
    abel
  | tmul v f =>
    rw [together_apply,map_add,LinearMap.add_apply]
    have e : dualUnits T a i j f t = -f (a.units G T i j t) :=
      finiteDualModule_action_apply G.algebraic.separates T (a.root G i j) f t
    simp only [eval_tmul,e,map_smul,neg_smul,sub_eq_add_neg]

def transpose (f : W →ₗ[ℂ] V ⊗[ℂ] 𝔻) : (W ⊗[ℂ] T.V) →ₗ[ℂ] V :=
  TensorProduct.lift ((eval T V).toLinearMap.comp f)

theorem transpose_apply (f : W →ₗ[ℂ] V ⊗[ℂ] 𝔻) (w : W) (t : T.V) :
    transpose T f (w ⊗ₜ[ℂ] t) = eval T V (f w) t := rfl

theorem transpose_injective {f g : W →ₗ[ℂ] V ⊗[ℂ] 𝔻}
    (h : transpose T f = transpose T g) : f = g :=
  LinearMap.ext fun w ↦ (eval T V).injective (LinearMap.ext fun t ↦
    DFunLike.congr_fun h (w ⊗ₜ[ℂ] t))

theorem equivariant {S : W →ₗ[ℂ] M.V ⊗[ℂ] 𝔻} :
    Compact.Intertwines E (G.units ((𝔗).obj M)) S ↔
      Compact.Intertwines (together E (G.units T)) (G.units M)
        (transpose T (V := M.V) S) := by
  have test (i j : Index p q) (w : W) (t : T.V) :
      eval T M.V (G.units ((𝔗).obj M) i j (S w)) t =
        G.units M i j (eval T M.V (S w) t) - eval T M.V (S w) (G.units T i j t) :=
    tensorDualEval_action G.algebraic.separates T M (Axial.E G i j) (S w) t
  constructor
  · rintro hs ⟨⟨i,j⟩,e⟩ z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul w t =>
      simp only [Compact.diagonalUnits,together_apply,map_add,transpose_apply]
      have hh : S (E i j w) = G.units ((𝔗).obj M) i j (S w) := hs ⟨(i,j),e⟩ w
      rw [hh,test,sub_add_cancel]
  rintro hs ⟨⟨i,j⟩,e⟩ w
  apply (eval T M.V).injective
  apply LinearMap.ext
  intro t
  have he := hs ⟨(i,j),e⟩ (w ⊗ₜ[ℂ] t)
  simp only [Compact.diagonalUnits,together_apply,map_add,transpose_apply] at he ⊢
  exact (eq_sub_iff_add_eq.mpr he).trans (test i j w t).symm

end Transfer


end Upq.Aq.Pf.Isotropic
end
