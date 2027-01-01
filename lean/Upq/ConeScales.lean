import Upq.ConeQuadratic

/-! # Spectral multiplication and invariance -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

variable {Y : Fin (d+1) → End ℂ V} {f g : V →ₗ[ℂ] ℂ}
  {u : ℕ → ℕ → ℂ} {b : ℤ} {t : ℝ}

/-- Action on evaluation at the identity by a function of the two central operators. -/
def Scales (X : Fin (d+1) → Fin (d+1) → End ℂ V) (f : V →ₗ[ℂ] ℂ)
    (u : ℕ → ℕ → ℂ) (g : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ m z : ℂ, ∀ x, tr X x = m • x → quad X x = z • x →
    g x = multiplier d u m z * f x

theorem exists_scales (X : Fin (d+1) → Fin (d+1) → End ℂ V) (f : V →ₗ[ℂ] ℂ)
    (u : ℕ → ℕ → ℂ) : ∃ g, Scales X f u g :=
  scale_two (tr X) (quad X) f (multiplier d u)

namespace Scales
variable (hg : Scales X f u g) (hc : CompactAction X B)
include hg

theorem on_scalar (h : Scalar X S m z) {x} (hx : x ∈ S) :
    g x = multiplier d u m z * f x :=
  hg m z x (h x hx).1 (h x hx).2

theorem on_trivial {x : V} (hx : ∀ i j, X i j x = 0) : g x = u 0 0 * f x := by
  have h : Label d 0 0 0 0 := by simp [Label]
  rw [hg 0 0 x (by simp [tr_apply,hx]) (by simp [quad_apply,hx]),h.value]

include hc

theorem kills (hs : Stable X S) (hf : ∀ x ∈ S, f x = 0) :
    ∀ x ∈ S, g x = 0 := by
  apply show S ≤ LinearMap.ker g from hc.induction hs _ ?_
  intro W _ hw _ m z h x hx
  rw [LinearMap.mem_ker,hg.on_scalar h hx,hf x (hw hx),mul_zero]

theorem relation {A : End ℂ V} {c : ℂ}
    (ht : ∀ v, A (tr X v) = tr X (A v)) (hq : ∀ v, A (quad X v) = quad X (A v))
    (hf : ∀ v, f (A v) = c * f v) (v : V) : g (A v) = c * g v := by
  suffices (⊤ : Submodule ℂ V) ≤ LinearMap.ker (g.comp A - c • g) from
    sub_eq_zero.mp (this (show v ∈ (⊤ : Submodule ℂ V) from trivial))
  refine hc.induction (S := ⊤) (fun _ _ _ _ ↦ trivial) _ ?_
  intro W _ _ _ m z h x hx
  have ht' : tr X (A x) = m • A x := by rw [← ht,(h x hx).1,map_smul]
  have hq' : quad X (A x) = z • A x := by rw [← hq,(h x hx).2,map_smul]
  change g (A x) - c * g x = 0
  rw [hg m z _ ht' hq',hg.on_scalar h hx,hf,mul_left_comm,sub_self]

theorem commute {A : End ℂ V} {c : ℂ} (h : ∀ i j v, A (X i j v) = X i j (A v))
    (hf : ∀ v, f (A v) = c * f v) (v : V) : g (A v) = c * g v :=
  hg.relation hc (fun x ↦ by simp only [tr_apply,map_sum,h])
    (fun x ↦ by simp only [quad_apply,map_sum,h]) hf v

theorem fixed (hf : Fixed X f) : Fixed X g := by
  intro i j x
  simpa using hg.relation hc (c := 0) (hc.tr_commute i.succ j.succ)
    (central X hc.bracket i.succ j.succ) (fun v ↦ by rw [hf i j,zero_mul]) x

end Scales
end Upq.Angular.Cone
end
