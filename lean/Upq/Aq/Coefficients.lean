import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner
import Upq.Aq.Coordinates
import Upq.UpperIrreducible
import Upq.AuxiliaryImage

/-! # The two actions on the upper invariant space -/

noncomputable section
open ClassicalFPP UniversalEnvelopingAlgebra
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A space with the indicated lower action and polynomial entries.
The variable in P is the spectral parameter of (111). -/
structure Coeff (q : ℕ) where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  D : Fin q → Fin q → Module.End ℂ V
  P : ℝ → Fin q → Fin q → Module.End ℂ V

attribute [instance] Coeff.group Coeff.module

variable {p q : ℕ}
namespace Coeff

def Stable (C : Coeff q) (S : Submodule ℂ C.V) : Prop :=
  (∀ i j, ∀ x ∈ S, C.D i j x ∈ S) ∧ ∀ z i j, ∀ x ∈ S, C.P z i j x ∈ S

def Simple (C : Coeff q) : Prop :=
  Nontrivial C.V ∧ ∀ S, C.Stable S → S ≠ ⊥ → S = ⊤

/-- An identification of coefficient actions with shift s.
A vector of D-weight μ on the left has weight μ + 2s on the right. -/
structure Change (C F : Coeff q) (s : ℝ) where
  e : C.V ≃ₗ[ℂ] F.V
  lower : ∀ i j x, F.D i j (e x) =
    e (C.D i j x) + (if i = j then 2 * (s:ℂ) else 0) • e x
  poly : ∀ z i j x, F.P (z+s) i j (e x) = e (C.P z i j x)

end Coeff

section
variable (G : UnitaryPair p q) (X : Representations.{0} G.pair)

abbrev rhoAction : UEA p q →ₐ[ℂ] Module.End ℂ X.V :=
  lift ℂ (G.coords.matrixAction X)

namespace Invariant
open CategoryTheory Representations
variable {G} {X Y : Representations.{0} G.pair}

theorem map_rho (f : X ⟶ Y) (u : UEA p q) (v : X.V) :
    linearMap f (rhoAction G X u v) = rhoAction G Y u (linearMap f v) :=
  SectionThree.intertwines_enveloping_lift (G.coords.matrixAction X) (G.coords.matrixAction Y) (linearMap f)
    (fun x ↦ (morphism_intertwines f).1 (G.coords.lie.symm x)) u v

end Invariant

theorem units_eq : Kernel.units (rhoAction G X) = G.units X := by
  funext i j
  exact lift_ι_apply ℂ _ _

theorem stableD (i j : Fin q) (x : X.V) (hx : x ∈ G.upperInvariants X) :
    Axes.D (G.units X) i j x ∈ G.upperInvariants X := by
  intro a b
  unfold Axes.D
  rw [commutator_eq (unit_bracket (G.matrix_units X) _ _ _ _),hx a b,map_zero]
  simp

theorem stableB (i j : Fin q) (x : X.V) (hx : x ∈ G.upperInvariants X) :
    CB (G.units X) i j x ∈ G.upperInvariants X := by
  intro a b
  rw [commutator_eq (CB_upper (G.matrix_units X) _ _ _ _),hx a b,map_zero,
    LinearMap.zero_apply,add_zero]

def W : Coeff q where
  V := G.upperInvariants X
  D i j := (Axes.D (G.units X) i j).restrict (stableD G X i j)
  P z i j := (Aux.P (G.units X) z i j).restrict
    (fun _ hx ↦ Aux.fixed_entry (G.matrix_units X) z i j hx)

def B (i j : Fin q) : Module.End ℂ (W G X).V :=
  (CB (G.units X) i j).restrict (stableB G X i j)

theorem W_at_offset (i j : Fin q) (v : (W G X).V) :
    (W G X).P (offset p q) i j v = -B G X i j v := by
  change _ = (-_ : G.upperInvariants X)
  apply Subtype.ext
  change Aux.P _ _ _ _ _ = -CB _ _ _ _
  simp [Aux.P,quad]

theorem W_formula (z : ℝ) (i j : Fin q) (v : (W G X).V) :
    let s := ((offset p q - z : ℝ) : ℂ)
    (W G X).P z i j v = (if i = j then s * (s - p) else 0) • v +
      s • (W G X).D i j v - B G X i j v := by
  let s := ((offset p q - z : ℝ) : ℂ)
  apply Subtype.ext
  change Aux.P (G.units X) z i j v.val = (if i = j then s * (s-p) else 0) • v.val +
    s • Axes.D (G.units X) i j v.val - CB (G.units X) i j v.val
  by_cases h : i = j <;> simp [h,Aux.P,quad,s]

end

end Upq.Aq
