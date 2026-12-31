import Upq.PieriLift
import Upq.PieriLeading

/-! # Pieri multiplicity spaces for a locally finite product action

Evaluation at the changed index is the inverse of the lifting isomorphism.
There is no finiteness condition on the multiplicity space.
-/

noncomputable section
namespace Upq
open Upq.Compact TensorPair PieriFormula
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Action p q V}

theorem Compact.pieriAt (b : Bool) (hr : Rational E) (μ ν : Dominant p q)
    (S : Submodule ℂ V) (hs : Stable E S) (hu : UniqueTop E μ S) :
    (Step (dir b) μ ν → Nonempty (weightSpace E μ S ≃ₗ[ℂ]
      weightSpace (tensor b E) ν (copies (Index p q) S))) ∧
    (¬ Step (dir b) μ ν → weightSpace (tensor b E) ν (copies (Index p q) S) = ⊥) := by
  constructor
  · rintro ⟨t,he⟩
    let f : weightSpace (tensor b E) ν (copies (Index p q) S) →ₗ[ℂ] weightSpace E μ S :=
      { toFun := fun x ↦ ⟨x.val t,(leading_at b hr hu he x.property).1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨(LinearEquiv.ofBijective f ⟨?_,?_⟩).symm⟩
    · intro x y h
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply (leading_at b hr hu he (Submodule.sub_mem _ x.property y.property)).2
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    · intro v
      obtain ⟨x,hx,heq⟩ := liftAt b hr hs he v.property
      exact ⟨⟨x,hx⟩,Subtype.ext heq⟩
  · intro h
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    by_contra hn
    obtain ⟨t,he,_⟩ := leading b hr hu hx hn
    exact h ⟨t,he⟩

theorem External.compactPieri {E : Action p q V} (h : Rational E) :
    Pieri E (dual E) (-1) ∧ Pieri E (defining E) 1 := by
  obtain ⟨r⟩ := External.compactResolution h
  exact ⟨fun μ ν S hs ↦ pieriAt true h μ ν S hs.1 (hs.uniqueTop r),
    fun μ ν S hs ↦ pieriAt false h μ ν S hs.1 (hs.uniqueTop r)⟩

end Upq
