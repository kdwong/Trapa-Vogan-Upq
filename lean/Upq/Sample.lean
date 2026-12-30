import Upq.RegularSequence
import Mathlib.LinearAlgebra.Projection

/-! # Simultaneous specialization on all regular sequences -/

noncomputable section
open Filter Finset LinearMap
namespace Upq.Specialization
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def regularSpace (V : Type) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (ℕ → V) where
  carrier := {f | ∃ x, Regular f x}
  zero_mem' := ⟨0,Regular.const _⟩
  add_mem' := by
    rintro f g ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,hx.add hy⟩
  smul_mem' := by
    rintro c f ⟨x,hx⟩
    exact ⟨_,Regular.smul (Scalar.const c) hx⟩

theorem value_exists (x : regularSpace V) : ∃ y, Regular x.val y := x.property

def value (V : Type) [AddCommGroup V] [Module ℂ V] : regularSpace V →ₗ[ℂ] V where
  toFun x := (value_exists x).choose
  map_add' x y := (value_exists (x+y)).choose_spec.unique
    ((value_exists x).choose_spec.add (value_exists y).choose_spec)
  map_smul' c x := (value_exists (c • x)).choose_spec.unique
    (Regular.smul (Scalar.const c) (value_exists x).choose_spec)

def sample (V : Type) [AddCommGroup V] [Module ℂ V] : (ℕ → V) →ₗ[ℂ] V :=
  (value V).exists_extend.choose

theorem Regular.sample_eq {f : ℕ → V} {x : V} (h : Regular f x) : sample V f = x := by
  let u : regularSpace V := ⟨f,x,h⟩
  have he : sample V f = value V u := DFunLike.congr_fun (value V).exists_extend.choose_spec u
  exact he.trans ((value_exists u).choose_spec.unique h)

theorem sampled {f : ℕ → V} (h : ∃ y, Regular f y) : Regular f (sample V f) := by
  obtain ⟨y,hy⟩ := h
  rwa [hy.sample_eq]

theorem sample_tail (N : ℕ) {f : ℕ → V} {x : V} (h : Regular f x) :
    sample V (fun q ↦ if N ≤ q then f q else 0) = x := by
  apply Regular.sample_eq
  exact h.congr (by filter_upwards [eventually_ge_atTop N] with i hi; rw [if_pos hi])

end Upq.Specialization
