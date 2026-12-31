import Upq.Aq.CompactWeightSum

/-! # The Weyl formula after a change of weight coordinates -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
open Angular
variable {α : Type} {h : ℕ} {V : Space h} {S : Finset (Weight h)} {μ : Weight h}

private def restore (g : Weight h → α → ℤ) :
    CompactCharacter.Polynomial h →+ AddMonoidAlgebra ℂ (α → ℤ) where
  toFun F := F.coeff.sum fun a n ↦ AddMonoidAlgebra.single (g a) n
  map_zero' := by simp
  map_add' F H := by
    rw [AddMonoidAlgebra.coeff_add,Finsupp.sum_add_index']
    · intros; simp
    · intros; exact AddMonoidAlgebra.single_add _ _ _

private theorem restore_single (g : Weight h → α → ℤ) (a : Weight h) (n : ℂ) :
    restore g (AddMonoidAlgebra.single a n) =
      AddMonoidAlgebra.single (g a) n := by
  change (AddMonoidAlgebra.single a n).coeff.sum
    (fun b c ↦ AddMonoidAlgebra.single (g b) c) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

def alternatingSum (u : Perm (Fin h) → α → ℤ) : RingOf α :=
  ∑ τ : Perm (Fin h), AddMonoidAlgebra.single (u τ) (τ.sign : ℤ)

theorem weyl_transport (hV : V.Simple μ) (hs : ∀ a, CompactCharacter.degree V a ≠ 0 → a ∈ S)
    (t : Weight h → α → ℤ) (u v : Perm (Fin h) → α → ℤ) (g : Weight h → α → ℤ)
    (hu : ∀ a τ, t a + u τ = g (a + CompactCharacter.shift τ))
    (hv : ∀ τ : Perm (Fin h), g (μ ∘ τ + CompactCharacter.shift τ) = v τ) :
    weightSum V S t * alternatingSum u = alternatingSum v := by
  let f := AddMonoidAlgebra.mapRingHom (α → ℤ) (Int.castRingHom ℂ)
  have hf : Function.Injective f := by
    intro a b he
    ext i
    have e := congrArg (fun u ↦ u.coeff i) he
    simpa [f] using e
  apply hf
  have he := congrArg (restore g) (CompactCharacter.weyl hV hs)
  rw [CompactCharacter.character,CompactCharacter.series,CompactCharacter.denominator_sum,
    sum_mul,map_sum,map_sum] at he
  rw [alternatingSum,alternatingSum,weightSum,sum_mul,map_sum,map_sum]
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum,mul_sum,map_sum,map_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,restore_single]
    simp [f,hu,CompactCharacter.degree]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [restore_single,hv]
  simp [f]

end Upq.Aq.Pf.WeylTensor
end
