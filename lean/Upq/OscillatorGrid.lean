import Upq.OscillatorHowe
import Upq.OscillatorVacuum

/-! # The polynomial coordinates and determinant characters of the unitary dual pair -/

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

open MvPolynomial Finset
namespace Grid
variable {p q : ℕ}

abbrev Slot (p q r s : ℕ) := Index p q × Index r s
abbrev Poly (p q r s : ℕ) := MvPolynomial (Slot p q r s) ℂ

/-- Matrix units in the defining and contragredient variables, respectively. -/
def move (u v : Slot p q r s) (f : Poly p q r s) := X u * pderiv v f

def row (i j : Index p q) (f : Poly p q r s) :=
  ∑ k : Index r s, if sign i = sign k then move (i,k) (j,k) f else -move (j,k) (i,k) f

def col (i j : Index r s) (f : Poly p q r s) :=
  ∑ k : Index p q, if sign k = sign i then move (k,i) (k,j) f else -move (k,j) (k,i) f

def constant (r s : ℕ) (t : ℝ) (i : Index p q) : ℂ :=
  t + sign i * ((r : ℂ) - s) / 2

theorem source_constant (hd : (r : ℤ)-s = a-b) (i : Index p q) :
    constant r s (sourceTwist a b) i = (entry (vacuum p q a b) i : ℂ) := by
  have h : (r : ℂ) - s = (a : ℂ) - b := by exact_mod_cast hd
  cases i <;> simp [constant,sourceTwist,sign,vacuum,h] <;> ring

theorem target_constant (p q : ℕ) (i : Index r s) :
    constant p q (targetTwist p q) i = (entry (vacuum r s 0 (q-p)) i : ℂ) := by
  cases i <;> simp [constant,targetTwist,sign,vacuum]
  ring

def Homogeneous (d : ℝ) (f : Poly p q r s) := ∀ m ∈ f.support, (m.degree : ℝ) = d

end Grid

namespace Stage
open Grid
variable {F : Stage S r s} {A : F.Actions}

/-- Polynomial realization in the signed variables. The ordinary
vacuum weights precede the two scalar twists. -/
structure Coordinates (A : F.Actions) (a b : ℤ) where
  basis : Poly D.p D.q r s ≃ₗ[ℂ] F.E.Y
  grade : ∀ f d, basis f ∈ F.E.poly.grade d ↔ Grid.Homogeneous d f
  source : ∀ i j : Index D.p D.q, sign i = sign j → ∀ f, A.U i j (basis f) =
    basis (row i j f + (if i = j then constant r s (sourceTwist a b) i else 0) • f)
  target : ∀ i j : Index r s, sign i = sign j → ∀ f, F.E.poly.E i j (basis f) =
    basis (col i j f + (if i = j then constant D.p D.q (targetTwist D.p D.q) i else 0) • f)

namespace Coordinates
variable (C : Coordinates A a b)

theorem source_action (hd : (r : ℤ)-s = a-b) (i j : Index D.p D.q) (h : sign i = sign j) (f) :
    A.U i j (C.basis f) = C.basis (row i j f +
      (if i = j then (entry (vacuum D.p D.q a b) i : ℂ) else 0) • f) := by
  rw [C.source _ _ h,source_constant hd]

theorem target_action (i j : Index r s) (h : sign i = sign j) (f) :
    F.E.poly.E i j (C.basis f) = C.basis (col i j f +
      (if i = j then (entry (vacuum r s 0 (D.q-D.p)) i : ℂ) else 0) • f) := by
  rw [C.target _ _ h,target_constant]

end Coordinates
end Stage
end Upq.Oscillator
end
