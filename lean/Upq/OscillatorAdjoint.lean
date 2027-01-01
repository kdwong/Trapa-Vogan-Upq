import Upq.OscillatorActions
import Upq.CompactCyclicForm
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Adjointness and commutation on the oscillator factor -/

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

private theorem skew (Z : D.G.g) (h : D.G.context.conjugation.lie Z = Z)
    (x y : F.J.B.V) :
    F.E.matrix 1 (F.J.ρ Z x) y = -F.E.matrix 1 x (F.J.ρ Z y) := by
  have hn : D.G.context.conjugation.lie (-Z) = -Z := by rw [map_neg,h]
  have hi (t : ℝ) : (path D.G hn t)⁻¹ = path D.G h t := by
    apply Subtype.ext
    apply Units.ext
    change NormedSpace.exp (-(t • D.G.coords.lie (-Z))) = NormedSpace.exp (t • D.G.coords.lie Z)
    rw [map_neg,smul_neg,neg_neg]
  have he := F.differential Z h x y 1 0
  have hf := (F.differential (-Z) hn y x 1 0).star
  simp only [one_mul,path_zero] at he
  simp only [one_mul,map_neg,LinearMap.neg_apply,
    Complex.star_def,F.E.conjugate,hi,path_zero] at hf
  exact he.unique hf

theorem infinitesimal (Z : D.G.g) (x y : F.J.B.V) :
    F.E.matrix 1 (F.J.ρ Z x) y = -F.E.matrix 1 x
      (F.J.ρ (D.G.context.conjugation.lie Z) y) := by
  let τ := D.G.context.conjugation
  have hr := F.skew (Z + τ.lie Z) (by rw [map_add,τ.involutive,add_comm]) x y
  have hi := F.skew (Complex.I • (Z - τ.lie Z)) (by
    rw [map_smulₛₗ,map_sub,τ.involutive,Complex.conj_I,neg_smul,← smul_neg,neg_sub]) x y
  simp only [map_add,LinearMap.add_apply] at hr
  simp only [map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,map_smulₛₗ,
    Complex.conj_I,smul_eq_mul] at hi
  have ht := mul_left_cancel₀ Complex.I_ne_zero
    (show Complex.I * (F.E.matrix 1 (F.J.ρ Z x) y - F.E.matrix 1 (F.J.ρ (τ.lie Z) x) y) =
      Complex.I * (F.E.matrix 1 x (F.J.ρ Z y) - F.E.matrix 1 x (F.J.ρ (τ.lie Z) y)) by
        linear_combination -hi)
  change _ = -F.E.matrix 1 x (F.J.ρ (τ.lie Z) y)
  linear_combination (hr + ht)/2

variable {F} (A : F.Actions)
namespace Actions

theorem adjoint : Adjoint A.U (F.E.ω 1) := by
  intro i j h u v
  obtain ⟨x,hx,hne⟩ := D.G.exists_vector_of_occurs D.X D.lowest.1
  have h0 : D.H.toForm x x ≠ 0 := fun e ↦ (D.norm x hx hne).ne' (by rw [e]; rfl)
  have he := F.infinitesimal (generator (D := D) i j) (F.E.pure u x) (F.E.pure v x)
  rw [conjugate_generator i j h,map_neg,LinearMap.neg_apply,map_neg,neg_neg] at he
  change F.E.matrix 1 (F.sourceAction i j _) _ = F.E.matrix 1 _ (F.sourceAction j i _) at he
  rw [A.pure_action i j h,A.pure_action j i h.symm,map_sub,LinearMap.sub_apply,map_sub,
    F.E.identity,F.E.identity,F.E.identity,F.E.identity,D.compact_adjoint i j h] at he
  exact mul_right_cancel₀ h0 (sub_left_inj.mp he)

theorem commute (hp : (F.E.ω 1).Positive) (i j : Index D.p D.q) :
    Intertwines F.E.poly.E F.E.poly.E (A.U i j) := by
  obtain ⟨x,hx,hn⟩ := D.G.exists_vector_of_occurs D.X D.lowest.1
  have hi : Function.Injective (F.elementary x) := by
    intro u v he
    apply sub_eq_zero.mp
    by_contra h
    have ht : F.E.pure (u-v) x = 0 := by rw [map_sub,LinearMap.sub_apply]; exact sub_eq_zero.mpr he
    have hz := F.E.identity (u-v) (u-v) x x
    rw [ht,map_zero] at hz
    exact (mul_ne_zero (fun e ↦ (hp _ h).ne' (by rw [e]; rfl))
      (fun e ↦ (D.norm _ hx hn).ne' (by rw [e]; rfl))) hz.symm
  rintro ⟨⟨a,b⟩,hab⟩ v
  apply hi
  have he := F.J.commute (generator (D := D) i j)
    (F.J.G.coords.generatorUnit (finSumFinEquiv a) (finSumFinEquiv b)) (F.E.pure v x)
  change F.J.G.units F.J.B a b _ = F.J.ρ _ (F.J.G.units F.J.B a b _) at he
  rw [A.joint,map_add,F.transport a b hab,F.transport a b hab,F.transport a b hab,A.joint] at he
  exact (add_right_cancel he).symm

end Actions
end Stage
end Upq.Oscillator
end
