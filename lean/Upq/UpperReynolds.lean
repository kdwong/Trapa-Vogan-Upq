import Upq.Interpolation
import Upq.UpperEvaluation

/-! # Averaging with respect to the upper compact group alone -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
namespace Compact

def upperAction (E : Action p n V) : Action p 0 V :=
  fun i j ↦ E (.inl (i.elim id Fin.elim0)) (.inl (j.elim id Fin.elim0))

theorem Rational.upperAction (he : Rational E) : Rational (upperAction E) := by
  constructor
  · rintro (i|i) (j|j) (k|k) (l|l) _ _ v
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | exact Fin.elim0 k | exact Fin.elim0 l | simpa [Compact.upperAction] using he.bracket (.inl i) (.inl j) (.inl k) (.inl l) rfl rfl v
  · intro x
    obtain ⟨U,hx,hs,hf⟩ := he.finite x
    exact ⟨U,hx,fun i j _ ↦ hs (.inl (i.elim id Fin.elim0)) (.inl (j.elim id Fin.elim0)) rfl,hf⟩
  · intro x
    apply Submodule.span_mono _ (he.integral x)
    rintro v ⟨z,hz⟩
    exact ⟨fun i ↦ z (.inl (i.elim id Fin.elim0)),fun i ↦ hz _⟩

/-- Every invariant class modulo an upper-stable subspace has an invariant representative. -/
def LiftsUpperInvariants (E : Action p n V) : Prop :=
  ∀ (N : Submodule ℂ V), (∀ a b : Fin p, ∀ x ∈ N, E (.inl a) (.inl b) x ∈ N) →
    ∀ x, (∀ a b : Fin p, E (.inl a) (.inl b) x ∈ N) → ∃ y, FixedUpper E y ∧ x-y ∈ N

theorem upper_reynolds (hr : Rational E) : LiftsUpperInvariants E := by
  intro N hn x hx
  obtain ⟨y,hy,he⟩ := Upq.Compact.reynolds hr.upperAction N
    (fun i j _ ↦ hn (i.elim id Fin.elim0) (j.elim id Fin.elim0)) x
    (fun i j _ ↦ hx (i.elim id Fin.elim0) (j.elim id Fin.elim0))
  exact ⟨y,fun i j ↦ hy (.inl i) (.inl j) rfl,he⟩

end Compact
end Upq
