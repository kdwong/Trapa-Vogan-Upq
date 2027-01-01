import Upq.HarmonicInvariants

/-! # Extending a column inclusion to polynomial tensors -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Stage
variable (F : Stage S r s)
variable {F} {F' : Stage S (r+1) (s+1)}
variable {A : F.Actions} {A' : F'.Actions} {c : Columns r s}

/-- The tensor in the larger space lies over the added vacuum factors
and has the prescribed contractions along the old oscillator space. -/
structure Extends (ψ : F.E.Y →ₗ[ℂ] F'.E.Y) (z : F.J.B.V) (w : F'.J.B.V) : Prop where
  mem : w ∈ F'.tensors (LinearMap.range ψ)
  agrees : ∀ u, F'.E.contraction w (ψ u) = F.E.contraction z u

namespace Extends
variable {ψ : F.E.Y →ₗ[ℂ] F'.E.Y} {z : F.J.B.V} {w v : F'.J.B.V}

theorem unique (hp : (F'.E.ω 1).Positive) (h : Extends ψ z w) (g : Extends ψ z v) : w = v := by
  apply sub_eq_zero.mp
  apply F'.on_tensors hp (sub_mem h.mem g.mem)
  rintro _ ⟨u,rfl⟩
  rw [map_sub,LinearMap.sub_apply,h.agrees,g.agrees,sub_self]

theorem pure (h : ∀ u v, F'.E.ω 1 (ψ u) (ψ v) = F.E.ω 1 u v)
    (u : F.E.Y) (x : D.X.V) : Extends ψ (F.E.pure u x) (F'.E.pure (ψ u) x) := by
  refine ⟨subset_span ⟨ψ u,LinearMap.mem_range_self _ _,x,rfl⟩,fun v ↦ ?_⟩
  rw [F'.E.contraction_pure,F.E.contraction_pure,h]

theorem add {t : F.J.B.V} (h : Extends ψ z w) (g : Extends ψ t v) :
    Extends ψ (z+t) (w+v) :=
  ⟨add_mem h.mem g.mem,fun u ↦ by
    rw [map_add,LinearMap.add_apply,h.agrees,g.agrees,map_add,LinearMap.add_apply]⟩

theorem smul (c : ℂ) (h : Extends ψ z w) : Extends ψ (c • z) (c • w) :=
  ⟨smul_mem _ c h.mem,fun u ↦ by
    rw [map_smulₛₗ,LinearMap.smul_apply,h.agrees,map_smulₛₗ,LinearMap.smul_apply]⟩

theorem exists_map (hp : (F.E.ω 1).Positive) (hp' : (F'.E.ω 1).Positive)
    (h : ∀ u v, F'.E.ω 1 (ψ u) (ψ v) = F.E.ω 1 u v) :
    ∃ L : F.J.B.V →ₗ[ℂ] F'.J.B.V, Function.Injective L ∧
      ∀ u x, L (F.E.pure u x) = F'.E.pure (ψ u) x := by
  have hex (v : F.J.B.V) : ∃ w, Extends ψ v w := by
    induction v using F.E.induction with
    | hp u x => exact ⟨_,pure h u x⟩
    | hz => exact ⟨0,⟨zero_mem _,by simp⟩⟩
    | ha _ _ hx hy => exact ⟨_,hx.choose_spec.add hy.choose_spec⟩
    | hs c _ hx => exact ⟨_,hx.choose_spec.smul c⟩
  choose f hf using hex
  let L : F.J.B.V →ₗ[ℂ] F'.J.B.V :=
    { toFun := f
      map_add' := fun x y ↦ unique hp' (hf _) ((hf x).add (hf y))
      map_smul' := fun c x ↦ unique hp' (hf _) ((hf x).smul c) }
  refine ⟨L,?_,fun u x ↦ unique hp' (hf _) (pure h u x)⟩
  intro u v he
  apply F.contraction_injective hp
  apply LinearMap.ext
  intro x
  rw [← (hf u).agrees,← (hf v).agrees,show f u = f v from he]

end Extends
end Stage
end Upq.Oscillator
end
