import Upq.CompactNegative
import Upq.FormLimit

/-! # Orthonormal coordinates for a positive subspace -/

noncomputable section
open ClassicalFPP
open scoped ComplexConjugate
namespace Upq.Sesqui
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {B : Sesqui V} {U : Submodule ℂ V} {n : ℕ}

/-- An orthonormal basis of a finite subspace of the algebraic module. -/
structure Frame (B : Sesqui V) (U : Submodule ℂ V) (n : ℕ) where
  e : Fin n → V
  mem : ∀ i, e i ∈ U
  ortho : ∀ i j, B (e i) (e j) = if i = j then 1 else 0
  expand : ∀ v ∈ U, ∑ i, B (e i) v • e i = v

def frame (hb : B.IsSymm) (hp : B.Positive) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (hn : Module.finrank ℂ U = n) : Frame B U n := by
  subst n
  let b := (B.comp U.subtype).compl₂ U.subtype
  let : InnerProductSpace.Core ℂ U :=
    positiveHermitianCore b ⟨fun _ _ ↦ hb.eq _ _⟩ (fun v hv ↦ hp v.val
      (fun e ↦ hv (Subtype.ext e)))
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore inferInstance
  let e := stdOrthonormalBasis ℂ U
  refine ⟨fun i ↦ (e i).val,fun i ↦ (e i).property,fun i j ↦ e.inner_eq_ite i j,?_⟩
  intro v hv
  have h := congrArg U.subtype (e.sum_repr ⟨v,hv⟩)
  simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at h
  exact h

namespace Frame
variable (b : Frame B U n)

theorem unit (i : Fin n) : B (b.e i) (b.e i) = 1 := by rw [b.ortho,if_pos rfl]

theorem nonzero (i : Fin n) : b.e i ≠ 0 := by
  intro e
  have h := b.unit i
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem belongs {W : Submodule ℂ V} (he : ∀ i, b.e i ∈ W) : U ≤ W := by
  intro v hv
  rw [← b.expand v hv]
  exact W.sum_mem (fun i _ ↦ W.smul_mem _ (he i))

end Frame
end Upq.Sesqui
end
