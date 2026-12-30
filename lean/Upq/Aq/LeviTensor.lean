import Upq.Aq.ExteriorTensor

/-! # The tensor identity for finite-dimensional Levi types

The first coordinate of a cell is the index of its factor. The second
is an integral entry of the infinitesimal character, with the ambient
shift restored. Entries in one factor are unordered. Repetitions inside
a factor correspond to a singular Weyl numerator. -/
noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open scoped Classical
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J : Columns} {c d : Column} {k δ : ℤ} {α β γ : Type}


def translateCell (k : ℤ) (f : ℤ → ℤ) (v : Cell) : Cell := (v.1,f v.2 + k)

def move (δ : ℤ) (v : α → Cell) (s : α → Bool) (i : α) : Cell :=
  ((v i).1,(v i).2 + δ * (s i).toNat)

abbrev EulerMap (G : UnitaryPair p q) :=
  Multiset ℤ → Multiset ℤ → Multiset Cell → Virtual G

def initial (V : EulerMap G) (I : Columns) := V (opens 0 I) (closes 0 I) (cells 0 I)

def deform (V : EulerMap G) : Cohomological G :=
  fun I k f ↦ V (opens 0 I) (closes 0 I) ((cells 0 I).map (translateCell k f))

/-- Centered Euler induction for finite-dimensional Levi types. The
operators are tensor product by an exterior power of the defining module
or its dual followed by projection to a generalized infinitesimal
character. -/
structure Family (G : UnitaryPair p q) where
  V : EulerMap G
  project : ℤ → Projectors G
  positive : ∀ δ, δ = 1 ∨ δ = -1 → ∀ m L, Monotone (project δ m L)
  singular : ∀ A B R, ¬ R.Nodup → V A B R = 0
  /-- Pieri's formula and the tensor identity before central selection. -/
  tensor : ∀ {I : Columns}, Signature I p q → ∀ {α : Type} [Fintype α] [DecidableEq α] (v : α → Cell),
    (enum v).Nodup → (enum v).map Prod.fst = opens 0 I + closes 0 I →
    ∀ δ, δ = 1 ∨ δ = -1 → ∀ (m : ℕ) (L : Multiset ℤ),
      project δ m L (V (opens 0 I) (closes 0 I) (enum v)) =
        ∑ s : α → Bool,
          if (∑ i, (s i).toNat) = m ∧ (enum (move δ v s)).map Prod.snd = L
            then V (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0
  /-- Concentration at a one-dimensional inducing representation. -/
  zero : ∀ {I X}, Signature I p q → Admissible I → Induces G I X →
    Subsingleton X.V → initial V I = 0
  simple : ∀ {I X}, Signature I p q → Admissible I → Induces G I X →
    ∀ (hc : X.IsHarishChandra) (hi : X.IsIrreducible), initial V I = singletonClass G ⟨X,hc,hi⟩

/-- Unprojected Euler induction. The variables consist of the sizes
of both compact parts of each factor and the shifted highest weights.
Equal entries in one factor give the zero Weyl numerator. -/
structure LeviInduction (G : UnitaryPair p q) where
  V : EulerMap G
  T : Exterior G
  /-- The centered Euler class at a character is the actual alternating
  sum of the normalized derived functors, in every range. -/
  line : ∀ {I}, Signature I p q → ∀ (P : Parabolic G I) (Z : Representations.{0} P.pair),
    P.character Z →
      EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
        P.N.degree (initial V I)
  singular : ∀ A B R, ¬ R.Nodup → V A B R = 0
  spectrum : ∀ {I}, Signature I p q → ∀ R : Multiset Cell,
    R.map Prod.fst = opens 0 I + closes 0 I →
      Supported (V (opens 0 I) (closes 0 I) R) (R.map Prod.snd)
  /-- Tensor identity and the exterior Pieri rule before projection. -/
  tensor : ∀ {I : Columns}, Signature I p q → ∀ {α : Type} [Fintype α] [DecidableEq α] (v : α → Cell),
    (enum v).Nodup → (enum v).map Prod.fst = opens 0 I + closes 0 I →
    ∀ δ, δ = 1 ∨ δ = -1 → ∀ m : ℕ,
      T.tensor δ m (V (opens 0 I) (closes 0 I) (enum v)) =
        ∑ s : α → Bool,
          if (∑ i, (s i).toNat) = m
            then V (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0

namespace LeviInduction
variable (M : LeviInduction G)

theorem selected (hs : Signature I p q) [Fintype α] [DecidableEq α] (v : α → Cell)
    (hn : (enum v).Nodup) (he : (enum v).map Prod.fst = opens 0 I + closes 0 I)
    (δ : ℤ) (hd : δ = 1 ∨ δ = -1) (m : ℕ) (L : Multiset ℤ) :
    M.T.project δ m L (M.V (opens 0 I) (closes 0 I) (enum v)) =
      ∑ s : α → Bool, if (∑ i, (s i).toNat) = m ∧ (enum (move δ v s)).map Prod.snd = L
        then M.V (opens 0 I) (closes 0 I) (enum (move δ v s)) else 0 := by
  apply M.T.selected (χ := fun s ↦ (enum (move δ v s)).map Prod.snd) (M.tensor hs v hn he δ hd m)
  intro s _
  apply M.spectrum hs
  rw [enum_map,← he,enum_map]
  rfl

theorem middle (hs : Signature I p q) (ha : Admissible I) (hx : Induces G I X) :
    Series G X (initial M.V I) := by
  obtain ⟨P,Z,hZ,⟨e⟩⟩ := hx
  exact (M.line hs P Z hZ).middle (External.trapa P Z hs (admissible_iff_mediocre.mp ha) hZ).1 e

def family : Family G where
  V := M.V
  project := M.T.project
  positive := M.T.positive
  singular := M.singular
  tensor := by
    intro I hs α _ _ v hn he
    exact M.selected hs v hn he
  zero := fun hs ha hx hn ↦ (M.middle hs ha hx).trivial hn
  simple := fun hs ha hx hc hi ↦ (M.middle hs ha hx).simple hc hi

end LeviInduction
/-- Knapp–Vogan's unprojected tensor identity with exterior Pieri,
the infinitesimal character formula and the Euler sum for characters. -/
axiom External.eulerInduction (G : UnitaryPair p q) : LeviInduction G

def External.leviCharacters (G : UnitaryPair p q) : Family G :=
  (External.eulerInduction G).family

end Upq.Aq.Pf
