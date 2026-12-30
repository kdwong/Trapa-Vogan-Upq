import ClassicalFPP.DeformationLocalGram
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic

noncomputable section

open Module
open scoped Polynomial

namespace ClassicalFPP

/-- A spanning family with polynomial Gram entries supplies the local bases
needed for the constant-inertia step of Theorem 3.12. -/
theorem deformation_inertia_eq_of_spanning_polynomial_gram
    {T I : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {E : T → Type*} [∀ t, AddCommGroup (E t)] [∀ t, Module ℝ (E t)]
    [∀ t, FiniteDimensional ℝ (E t)] (Q : ∀ t, QuadraticForm ℝ (E t))
    (m : ℕ) (hdim : ∀ t, finrank ℝ (E t) = m) (hnd : ∀ t, (Q t).radical = ⊥)
    (r : T → ℝ) (hr : Continuous r) (w : ∀ t, I → E t)
    (hs : ∀ t, Submodule.span ℝ (Set.range (w t)) = ⊤)
    (hp : ∀ i j, ∃ p : ℂ[X], ∀ t,
      QuadraticMap.associatedHom ℝ (Q t) (w t i) (w t j) = (p.eval (r t : ℂ)).re)
    (s t : T) : sigPos (Q s) = sigPos (Q t) ∧ sigNeg (Q s) = sigNeg (Q t) := by
  classical
  choose p hp using hp
  apply deformation_inertia_eq_of_local_gram Q m hdim hnd ?_ s t
  intro u
  obtain ⟨κ, a, _, ha, hli⟩ := exists_linearIndependent' ℝ (w u)
  let b : Basis κ ℝ (E u) := Basis.mk hli (ha.trans (hs u)).ge
  let : Finite κ := Module.Finite.finite_basis b
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin m := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans (hdim u))
  let c := b.reindex e
  let k := a ∘ e.symm
  let f (v : T) := Fintype.linearCombination ℝ (fun i ↦ w v (k i))
  have hf : f u = c.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp [f, c, k, b, Basis.equivFun_symm_apply, Fintype.linearCombination_apply, Function.comp]
  refine ⟨f, hf ▸ c.equivFun.symm.bijective, ?_⟩
  have h (z : T × (Fin m → ℝ)) : Q z.1 (f z.1 z.2) =
      ∑ i, z.2 i * ∑ j, z.2 j * ((p (k j) (k i)).eval (r z.1 : ℂ)).re := by
    rw [← QuadraticMap.associated_eq_self_apply ℝ (Q z.1)]
    simp only [f, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, hp]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_snd).mul <|
    continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_snd).mul <|
        Complex.continuous_re.comp ((p (k j) (k i)).continuous.comp
          (Complex.continuous_ofReal.comp (hr.comp continuous_fst)))

end ClassicalFPP
