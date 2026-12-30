import Upq.CompactInvariants
import Upq.AdjointFiltration
import Upq.EnvelopingDensity
import Upq.DoublePieri

/-! # Interpolation on a finite compact submodule

The Jacobson density theorem applies to the original module. The passage
to the two tensor factors is proved by taking individual matrix entries. -/

noncomputable section
open ClassicalFPP UniversalEnvelopingAlgebra Finset
namespace Upq

attribute [local instance 100] LieRing.ofAssociativeRing
namespace External
open Upq.Compact
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Highest weight classification and complete reducibility. A nonzero
highest vector generates a simple summand. A homomorphism on this summand
extends by zero on a complement. -/
axiom highestHom {E : Action p q V} (hr : Rational E)
    {μ : Dominant p q} {v w : V} (hv : v ∈ highest E μ) (hne : v ≠ 0)
    (hw : w ∈ highest E μ) :
    ∃ T : Module.End ℂ V, Intertwines E E T ∧ T v = w

end External

namespace Kernel
open Upq.Compact TensorPair
variable {ι V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq ι]

def insertAt (k l : ι) : V →ₗ[ℂ] Space ι V where
  toFun v i j := if i = k then if j = l then v else 0 else 0
  map_add' := by intro x y; funext i j; by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]
  map_smul' := by intro c x; funext i j; by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]

def entryMap (T : Module.End ℂ (Space ι V)) (i j l k : ι) : Module.End ℂ V where
  toFun v := T (insertAt k l v) i j
  map_add' := by intro x y; simp
  map_smul' := by intro c x; simp

theorem expand_entries [Fintype ι] (T : Module.End ℂ (Space ι V)) (x : Space ι V) (i j : ι) :
    ∑ k, ∑ l, entryMap T i j l k (x k l) = T x i j := by
  have h : ∑ k, ∑ l, insertAt k l (x k l) = x := by
    funext a b
    simp [Finset.sum_apply, insertAt, sum_ite_irrel]
  exact (by simpa [map_sum, Finset.sum_apply, entryMap] using
    congrArg (fun y ↦ T y i j) h)

end Kernel

namespace Datum
open Kernel Upq.Compact TensorPair

theorem interpolate (D : Datum) (S : Submodule ℂ D.X.V) [FiniteDimensional ℂ S]
    (T : Module.End ℂ D.ArraySpace) :
    ∃ B : Kernel.Array D.p D.q, ∀ x ∈ copies (Index D.p D.q) (copies (Index D.p D.q) S),
      evaluate D.envelopingAction B x = T x := by
  choose B hB using fun i j l k ↦ D.G.envelopingDensity D.X D.hc D.irr S
    (entryMap T i j l k)
  refine ⟨B, ?_⟩
  intro x hx
  funext i j
  rw [evaluate_apply, ← expand_entries T x]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ hB i j l k _ (hx k l)

end Datum
end Upq
