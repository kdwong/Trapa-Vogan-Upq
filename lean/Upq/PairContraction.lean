import Upq.LinkAction
import Upq.PeelAction
import Upq.OneMore

/-! # Removing or inserting the identity tensor in the first position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

def pairCap (d : ℕ) : (L.carried (d+1)).V →ₗ[ℂ] (L.power d).V :=
  (L.power d).cap ∘ₗ L.frontPair d

def pairCup (d : ℕ) : (L.power d).V →ₗ[ℂ] (L.carried (d+1)).V :=
  L.undoPair d ∘ₗ (L.power d).cup

theorem cap_peel (p : (L.carried (d+1)).V) :
    L.pairCap d p = L.contragredient.peel L L.cap d p := by
  apply L.entries_ext
  intro a
  rw [pairCap,comp_apply,peel_entry,cap_apply,cap_apply,map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [front_entry,column_apply]

theorem pairCap_Cup (p : (L.power d).V) :
    L.pairCap d (L.pairCup d p) = (n:ℂ) • p := by
  rw [pairCap,pairCup,comp_apply,comp_apply,pair_undo,cap_cup]

theorem pairCup_Cap (q : (L.carried (d+1)).V) :
    L.pairCup d (L.pairCap d q) = L.link 0 q := by
  apply L.pair_inj
  rw [pairCup,comp_apply,pair_undo,link_first]
  rfl

theorem pairCup_inner (p : (L.power d).V) (q : (L.carried (d+1)).V) :
    ⟪L.pairCup d p,q⟫_ℂ = ⟪p,L.pairCap d q⟫_ℂ := by
  rw [← pair_inner,pairCup,comp_apply,pair_undo,cup_inner]
  rfl

theorem pairCap_equiv (d : ℕ) (i j : Fin n) (q : (L.carried (d+1)).V) :
    (L.power d).E i j (L.pairCap d q) = L.pairCap d ((L.carried (d+1)).E i j q) := by
  rw [pairCap,comp_apply,comp_apply,cap_eqv,pair_equiv]

theorem pairCup_equiv (d : ℕ) (i j : Fin n) (p : (L.power d).V) :
    (L.carried (d+1)).E i j (L.pairCup d p) = L.pairCup d ((L.power d).E i j p) := by
  rw [pairCup,comp_apply,comp_apply,undo_equiv,cup_eqv]

end Space
end Upq.Angular
