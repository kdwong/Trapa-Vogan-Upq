import ClassicalFPP.SectionThreeClassicalRange
import ClassicalFPP.SectionThreeTerminalCoordinates

noncomputable section

open Module LieAlgebra
open scoped BigOperators Classical TensorProduct

namespace ClassicalFPP.SectionThree

universe u v

variable {A₀ B : Type u} {g₀ : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}

/-- The type B terminal assertion of Lemma 3.5, with separate fundamental
chains and the actual shifted nilradical coroot pairings. -/
theorem terminal_typeB_parabolic_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (form : Q.C.rootSystem.InvariantForm) {r : ℕ}
    (e : Basis (Fin (r + 1)) ℂ (Module.Dual ℂ Q.C.h)) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ i j, form.form (e i) (e j) = if i = j then c else 0)
    (hgrade : ∀ i, e i Q.grading = 1)
    (hroot : ∀ β, IsClassicalCoordinateRoot e (Q.C.rootSystem.root β))
    (a : Fin (r + 1) → ℝ) (ha : Antitone a) (hterminal : 1 < 2 * a (Fin.last r))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (e.repr (param + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  have hpos := terminal_chains_positive_typeB a ha hterminal size s coordinate habs hmean hstep
  apply full_unitary_classical_parabolic_good_range Q param form e c hc
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using he i j) hgrade hroot
  intro k
  obtain ⟨i, j, rfl⟩ := hcover k
  rw [← hsigned]
  exact hpos i j

/-- The type D terminal assertion of Lemma 3.5. The terminal bound is the
sum of the two smallest absolute coordinates, and each chain uses distinct
coordinate positions. -/
theorem terminal_typeD_parabolic_good_range
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (form : Q.C.rootSystem.InvariantForm) {r : ℕ}
    (e : Basis (Fin (r + 2)) ℂ (Module.Dual ℂ Q.C.h)) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ i j, form.form (e i) (e j) = if i = j then c else 0)
    (hgrade : ∀ i, e i Q.grading = 1)
    (hroot : ∀ β, IsClassicalCoordinateRoot e (Q.C.rootSystem.root β))
    (a : Fin (r + 2) → ℝ) (ha : Antitone a) (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    {I : Type*} (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 2))
    (hcoordinate : ∀ i, Function.Injective (coordinate i))
    (hcover : ∀ k, ∃ i j, coordinate i j = k)
    (hsigned : ∀ i j, s i j = (e.repr (param + Q.rhoU) (coordinate i j)).re)
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  have hpos := terminal_chains_positive_typeD a ha hnonzero hterminal size s coordinate
    hcoordinate habs hmean hstep
  apply full_unitary_classical_parabolic_good_range Q param form e c hc
    (fun i j ↦ by split_ifs with hij <;> simpa [hij] using he i j) hgrade hroot
  intro k
  obtain ⟨i, j, rfl⟩ := hcover k
  rw [← hsigned]
  exact hpos i j

end ClassicalFPP.SectionThree
