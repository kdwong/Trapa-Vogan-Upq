import Upq.Aq.RefinedRoots
import Upq.Aq.RefinedDegree

/-! # A common type VZ refinement of the two standard inductions -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
open Angular Pf Pf.Isotropic
variable {p q : ℕ} {D : Data p q} {δ : AllSlots q (p-q) ≃ D.Index}
  {γ : Weight q} {t : Fin q → ℝ} {κ : Weight (p-q)}

/-- The conditions for applying the two standard-module realizations.
The characters at the common Levi agree on its compact and split tori.
The order on the imaginary roots is the upper triangular order of
the compact remaining factor. -/
structure Comparison (D : Data p q) (δ : AllSlots q (p-q) ≃ D.Index)
    (γ : Weight q) (t : Fin q → ℝ) (κ : Weight (p-q)) : Prop
    extends D.Matches δ γ t κ, D.Refinement where
  dominant : StrictAnti (fun i ↦ D.gamma (δ (rest i)))
  inner_typeL : ∀ k, Monotone (fun i ↦ D.innerGamma ⟨k,i⟩)
  twist : ∀ v, D.adjusted v = D.innerGamma v - (D.innerTrace v : ℝ)/2
  circle : ∀ i, D.adjusted (δ (pos i)) + D.adjusted (δ (neg i)) =
    ((D.angular (δ (pos i)).1 - D.innerTrace (δ (pos i)) : ℤ) : ℝ)
  axis : ∀ i, D.adjusted (δ (pos i)) - D.adjusted (δ (neg i)) = t i
  residual : ∀ i, D.adjusted (δ (rest i)) =
    ((D.a (δ (rest i)).1 - min (D.r (δ (rest i)).1) (D.s (δ (rest i)).1) : ℤ) : ℝ)
  degrees : p.choose 2 + q.choose 2 =
    D.degree + ∑ k, ((D.r k).choose 2 + (D.s k).choose 2)

theorem Matches.comparison (m : D.Matches δ γ t κ) (h : D.Standard) (hκ : Antitone κ) :
    D.Comparison δ γ t κ := by
  refine ⟨m,h.refinement,?_,h.inner_order,D.adjusted_eq,?_,?_,
    fun i ↦ h.adjusted_fixed _ (m.fixed i),h.refined_degree⟩
  · intro i j hij
    simp only [m.differential]
    change (κ j : ℝ) + rho _ j < (κ i : ℝ) + rho _ i
    apply add_lt_add_of_le_of_lt (Int.cast_le.mpr (hκ hij.le))
    have ht : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
    unfold rho
    linarith
  · intro i
    rw [m.paired]
    exact (D.adjusted_pair _).1
  intro i
  have hr := m.differential (neg i)
  have hl := m.differential (pos i)
  change D.gamma (δ (pos i)) = ((γ i : ℝ) + t i)/2 at hl
  change D.gamma (δ (neg i)) = ((γ i : ℝ) - t i)/2 at hr
  rw [m.paired,gamma,D.reflected] at hr
  change D.lambda (δ (pos i)).1 - -D.radial (δ (pos i)) = _ at hr
  unfold gamma at hl
  rw [m.paired,(D.adjusted_pair _).2]
  linarith

end Upq.Aq.Vogan.Data
end
