import Upq.OppositePath
import Upq.HarmonicTransition
import Upq.PlaneCoefficients
import Upq.PlaneIntegral

/-! # Compact pictures of normalized real parabolic induction

The paired axes are labelled throughout. The order of the signed
parameters specifies the flag defining the induction. On the compact
picture the group action is independent of the signed parameters. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
namespace Upq.Picture
open Angular Angular.Order

variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} (C : Picture G T γ)

abbrev Actions (G : UnitaryPair p n) (T : Representations.{0} G.pair) :=
  Signed n → G.g → Module.End ℂ T.V

structure Carries (G : UnitaryPair p n) (T : Representations.{0} G.pair) (π : Actions G T)
    (a b : Signed n) (J : Module.End ℂ T.V) : Prop where
  lie : ∀ Z x, J (π a Z x) = π b Z (J x)
  compact : ∀ k x, J (atPoint k T.coaction x) = atPoint k T.coaction (J x)
  units : Compact.Intertwines (G.units T) (G.units T) J

def upperFixed (G : UnitaryPair p n) (T : Representations.{0} G.pair) (v : T.V) :=
  ∀ i j, G.units T (.inl i) (.inl j) v = 0

/-- Restriction to the fiber U(p−n+1,1). Upper invariance selects the
constant harmonic in the first variable. -/
def ConeAction (G : UnitaryPair p n) (T : Representations.{0} G.pair)
    (J : Module.End ℂ T.V) (b : ℤ) (t : ℝ) : Prop :=
  ∃ u : ℕ → ℕ → ℂ, Nonempty (Harmonics (p-n) b t u) ∧
    ∀ v, upperFixed G T v → J v = u 0 0 • v

/-- Restriction to a plane GL(2,ℂ). The scalars are those of the
rank-one integral before specifying the overall normalization. -/
def PlaneAction (J : Module.End ℂ T.V) (c : Crossing n) : Prop :=
  ∃ u : ℕ → ℂ, PlaneCoefficients (Space.diff γ c.i c.j) c.x u ∧
    ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
      ∀ l, L.String γ c.i c.j l x → ∀ v, C.ev (J (S v)) = u l * C.ev (S v)

/-- The compact integral for opposite parameters and the elementary
rank-one intertwiners, with no condition on their total product. -/
structure Family (A : Order n) (π : Actions G T) : Prop where
  start : ∀ Z, π A.start Z = T.action Z
  opposite : ∀ Z x y, C.metric (T.action Z x) y =
    C.metric x (-(π A.finish (G.context.conjugation.lie Z) y))
  metric : ∀ k x y, C.metric (atPoint (G.context.conjugation.coordinate.point k).ofConv
    T.coaction x) (atPoint k.ofConv T.coaction y) = C.metric x y
  cone : ∀ (s : Signed n) (i : Fin n) (t : ℝ), 0 ≤ t →
    (indices A.start).Perm (indices (s ++ [(i,t)])) →
    ∃ J, Carries G T π (s ++ [(i,t)]) (s ++ [(i,-t)]) J ∧ ConeAction G T J (γ i) t
  plane : ∀ (s r : Signed n) (i j : Fin n) (x y : ℝ) (c : Crossing n),
    (c.i = i ∧ c.j = j ∨ c.i = j ∧ c.j = i) → c.x = x-y → c.i ≠ c.j → 0 ≤ c.x →
    (indices A.start).Perm (indices (s ++ (i,x)::(j,y)::r)) →
    ∃ J, Carries G T π (s ++ (i,x)::(j,y)::r) (s ++ (j,y)::(i,x)::r) J ∧ C.PlaneAction J c

end Upq.Picture
