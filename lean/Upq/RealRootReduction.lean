import Upq.WeakStandards
import Upq.LowestExistence

/-! # The singular real-root reduction -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.WeakStandards
open Angular Representations
variable {p q r : ℕ} {G : UnitaryPair p q} (S : WeakStandards G)

theorem compact {X : (S.factor r).HC} (hX : S.limits X) (γ : Weight r) (ν : Fin r → ℝ)
    (μ : Dominant p q) : G.Occurs ((S.induce γ ν).obj X) μ ↔
      G.Occurs ((S.induce γ 0).obj X) μ := by
  rw [G.occurs_iff_positive _ (S.hc hX γ ν),G.occurs_iff_positive _ (S.hc hX γ 0),
    S.restriction hX γ ν]

/-- Nonvanishing at zero follows from an ordinary parameter and
compact restriction. -/
theorem nonzero {X : (S.factor r).HC} (hX : S.limits X) (γ : Weight r) :
    Nontrivial ((S.induce γ 0).obj X).V := by
  let ν : Fin r → ℝ := fun _ ↦ 1
  obtain ⟨J,_⟩ := S.ordinary hX γ ν
    ((RealCoroot.regular_iff _ _ _).mpr (fun _ _ ↦ one_ne_zero))
  obtain ⟨μ,hμ⟩ := G.exists_lowest _ J.hc J.simple
  have h := (S.compact hX γ ν μ).mp (J.occurs (S.hc hX γ ν) hμ.1)
  obtain ⟨x,_,hx⟩ := (G.occurs_iff_highest _ (S.hc hX γ 0) μ).mp h
  exact ⟨x,0,hx⟩

theorem langlands {X : (S.factor r).HC} (hX : S.limits X) {γ : Weight r} {ν : Fin r → ℝ}
    (hr : ∀ i, Odd (γ i - (remaining p q r : ℤ)) → ν i ≠ 0)
    (Q : G.SimpleQuotient ((S.induce γ ν).obj X)) (μ : Dominant p q)
    (hm : G.Lowest ((S.induce γ ν).obj X) μ) : G.Occurs Q.Y μ := by
  obtain ⟨J,hJ,h⟩ := S.ordinary hX γ ν ((RealCoroot.regular_iff _ _ _).mpr hr)
  obtain ⟨e⟩ := hJ Q
  exact UnitaryPair.occurs_of_surjective (morphism_intertwines e.hom)
    (surjective_of_epi e.hom) (h μ hm)

/-- Choose the limits of discrete series in the inner unitary
induction once. They give summands at every point of the wall,
including the origin. -/
theorem schmid {X : (S.factor (r+1)).HC} (hX : S.limits X)
    {γ : Weight (r+1)} {i : Fin (r+1)}
    (ho : Odd (γ i - (remaining p q (r+1) : ℤ))) :
    ∃ (n : ℕ) (_ : n = 1 ∨ n = 2) (Y : Fin n → (S.factor r).HC), (∀ j, S.limits (Y j)) ∧
      ∀ ν : Fin (r+1) → ℝ, ν i = 0 →
        Decomposition ((S.induce γ ν).obj X)
          (fun j ↦ (S.induce (γ ∘ i.succAbove) (ν ∘ i.succAbove)).obj (Y j)) := by
  obtain ⟨n,hn,Y,hY,h⟩ := S.rankOne hX (γ i) (fun u ↦ by rw [RealCoroot.sign,ho.neg_one_zpow])
  refine ⟨n,hn,Y,hY,fun ν hz ↦ ?_⟩
  obtain ⟨e⟩ := S.stages hX γ ν i hz
  let := S.additive (γ ∘ i.succAbove) (ν ∘ i.succAbove)
  exact h.induce _ e

end Upq.WeakStandards
end
