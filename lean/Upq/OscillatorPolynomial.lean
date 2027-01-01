import Upq.OscillatorElementary
import Upq.GridLayers

/-! # The graded polynomial representation of a unitary dual pair -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace Upq.Compact MvPolynomial Finset

namespace Joint
open Grid
variable {W : Joint D r s}

/-- The two compact Lie algebras on polynomial coordinates. -/
structure Polynomial (W : Joint D r s) (a b : ℤ) where
  basis : Poly D.p D.q r s ≃ₗ[ℂ] W.B.V
  source : ∀ i j : Index D.p D.q, sign i = sign j → ∀ f, D.G.units W.source i j (basis f) =
    basis (row i j f + (if i = j then constant r s (sourceTwist a b) i else 0) • f)
  target : ∀ i j : Index r s, sign i = sign j → ∀ f, W.G.units W.B i j (basis f) =
    basis (col i j f + (if i = j then constant D.p D.q (targetTwist D.p D.q) i else 0) • f)

namespace Polynomial
variable (L : Polynomial W a b)

def grade (d : ℝ) := (layer D.p D.q r s d).comap L.basis.symm.toLinearMap

theorem graded (f : Poly D.p D.q r s) (d : ℝ) :
    L.basis f ∈ L.grade d ↔ f ∈ layer D.p D.q r s d := by
  change L.basis.symm (L.basis f) ∈ layer D.p D.q r s d ↔ _
  rw [L.basis.symm_apply_apply]

theorem stable (d : ℝ) : Stable (D.G.units W.source) (L.grade d) := by
  intro i j hij v hv
  obtain ⟨f,rfl⟩ := L.basis.surjective v
  rw [L.source i j hij]
  apply (L.graded _ d).mpr
  have hf := (L.graded _ _).mp hv
  exact Submodule.add_mem _ (row_mem hf _ _) (Submodule.smul_mem _ _ hf)

def poly : PolynomialSpace r s 0 ((D.q:ℤ)-D.p) where
  V := W.B.V
  E := W.G.units W.B
  rational := (W.G.differential_decomposition W.B).1
  grade := L.grade
  stable := by
    intro d i j hij v hv
    obtain ⟨f,rfl⟩ := L.basis.surjective v
    rw [L.target i j hij,L.graded]
    have hf := (L.graded _ _).mp hv
    exact Submodule.add_mem _ (col_mem hf _ _) (Submodule.smul_mem _ _ hf)
  monomial := by
    intro d η v hv hw hn
    obtain ⟨f,rfl⟩ := L.basis.surjective v
    have hf : f ≠ 0 := fun h ↦ hn (h ▸ map_zero L.basis)
    obtain ⟨m,hm⟩ := support_nonempty.mpr hf
    obtain ⟨u,v,he,hd⟩ := col_counts m
    refine ⟨u,v,fun i ↦ ?_,Eq.trans ?_ hd⟩
    · have h := hw i
      rw [L.target _ _ rfl,if_pos rfl,target_constant,← map_smul] at h
      exact (col_eigen (L.basis.injective h) hm).trans (he i)
    · exact ((mem_layer f d).mp ((L.graded _ _).mp hv) m hm).symm

end Polynomial
end Joint
end Upq.Oscillator
end
