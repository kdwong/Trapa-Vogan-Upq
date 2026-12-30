import Upq.LayerEntries

/-! # Grouping the first factor with the coefficient space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

variable (L)

def rebase (d : ℕ) : (L.power (d+1)).V →ₗ[ℂ] (L.defining.power d).V :=
  L.peel L.defining LinearMap.id d

theorem rebase_entry (a : Indices d n) (x : (L.power (d+1)).V) :
    L.defining.entry a (L.rebase d x) = L.column a x :=
  L.peel_entry L.defining LinearMap.id a x

theorem rebase_weight {x : (L.power (d+1)).V} (hx : x ∈ (L.power (d+1)).weight η) :
    L.rebase d x ∈ (L.defining.power d).weight η :=
  L.peel_weight L.defining LinearMap.id (fun _ _ _ ↦ rfl) hx

theorem rebase_later (A : Order n) (u : Weight n) (z : ℝ) (x : (L.power (d+1)).V) :
    L.rebase d (A.later L u (fun i ↦ z+i.rev.val) x) =
      A.falling L.defining u z d (L.rebase d x) :=
  A.peel_later L u L.defining LinearMap.id (fun _ _ _ ↦ rfl) _ x

variable {L}

theorem LayerMap.expand_peel {N : Space (n+1)} {c : ℤ} (F : LayerMap L M b)
    (G : LayerMap L.defining N c) (g : M.Bundle →ₗ[ℂ] N.V)
    (hg : ∀ y, g (F.into y) = G.f y) (x : (L.power (d+1)).V) :
    M.peel N g d ((F.expand (d+1)).f x) = (G.expand d).f (L.rebase d x) := by
  apply N.entries_ext
  intro a
  rw [peel_entry]
  rcases labels_cases a with ⟨j,rfl⟩|⟨i,hi⟩
  · rw [F.column_old,hg,G.expand_old,rebase_entry]
  · rw [F.column_zero _ _ _ hi,map_zero,G.expand_zero _ _ _ hi]

end Upq.Angular.Space
