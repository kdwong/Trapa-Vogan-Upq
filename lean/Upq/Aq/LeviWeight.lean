import Upq.Aq.OneFactor

/-! # Characters of tensor products on the Levi torus -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q n : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {α : Type} (e : α ≃ Fin (p+q)) {r x y : α → ℤ} {k : Fin I.length}
  {X Y : Representations.{0} P.pair}

theorem times_character [FiniteDimensional ℂ X.V] [FiniteDimensional ℂ Y.V] {F H : RingOf α}
    (hx : IsCharacter (diagonal P e X) F) (hy : IsCharacter (diagonal P e Y) H) :
    IsCharacter (diagonal P e (times P X Y)) (F * H) := by
  obtain ⟨f,hf⟩ := P.diagonal_torus
  obtain ⟨s,b,w,hw⟩ := torus_basis Y (P.diagonal ∘ e) f e (fun i ↦ hf (e i))
  have : Finite s := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  have h := character_of_eigenbasis (A := diagonal P e Y) b w hw
  have ht := moment_ext fun t ↦ (hy t).trans (h t).symm
  rw [ht]
  let A : α → Module.End ℂ (X.V ⊗[ℂ] Y.V) := diagonal P e (times P X Y)
  refine IsCharacter.tensor hx A b w ?_
  intro i j v
  refine (tensorProduct_action_tmul X Y P.leviPresentation.separates
    (P.diagonal (e i)) v (b j)).trans ?_
  change (X.action (P.diagonal (e i))) v ⊗ₜ[ℂ] b j + v ⊗ₜ[ℂ] (Y.action ((P.diagonal ∘ e) i)) (b j) =
    (X.action (P.diagonal (e i)) v + (w j i:ℂ) • v) ⊗ₜ[ℂ] b j
  rw [hw,TensorProduct.add_tmul,TensorProduct.smul_tmul]

theorem times_zero {a b} (hx : units P X (a,b) = 0) (hy : units P Y (a,b) = 0) :
    units P (times P X Y) (a,b) = 0 := by
  apply TensorProduct.ext'
  intro v w
  refine (tensorProduct_action_tmul X Y P.leviPresentation.separates (P.matrixUnit a b) v w).trans ?_
  change units P X (a,b) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] units P Y (a,b) w = 0
  rw [hx,hy,LinearMap.zero_apply,LinearMap.zero_apply,TensorProduct.tmul_zero,TensorProduct.zero_tmul,
    add_zero]

end Upq.Aq.Pf.WeylTensor
end
