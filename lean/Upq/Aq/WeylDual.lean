import Upq.Aq.RadialTrace
import Upq.Aq.WeylCharacter

/-! # The dual Weyl identity in an arbitrary order of the upper coordinates -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open CompactWeights
variable {p q : ℕ} {α : Type} [Fintype α] [DecidableEq α] (e : α ≃ Fin p)

/-- The character of the dual upper representation in the order e.
The lower entries in these monomials are zero. -/
def dualUpper (q : ℕ) (L : Multiset ℤ) : Formal α q :=
  ∑ b ∈ box p L, AddMonoidAlgebra.single (-(b ∘ e),0)
    ((Module.finrank ℂ ((typeOf p L).weight b)) : ℂ)

def upperDual (q : ℕ) : Formal α q :=
  ∏ a ∈ (univ.filter fun a : α × α ↦ e a.1 < e a.2),
    (1 - monomial (basic a.1 - basic a.2,0))

/-- Weyl character formula for the dual of one compact representation. -/
def DualWeyl (q : ℕ) (u : α → ℤ) : Prop :=
  dualUpper e q (enum u) * upperDual e q =
    ∑ τ : Perm α,
      AddMonoidAlgebra.single ((delta (q := q) e).1 - (shiftedTarget e u ∘ τ),0) (ε τ)


open Upq.CompactCharacter

def dualMap (q : ℕ) : Angular.Weight p →+ Weight α q where
  toFun a := (-(a ∘ e),0)
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm]

def dualHom (q : ℕ) : CompactCharacter.Polynomial p →+* Formal α q :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (dualMap e q)

omit [Fintype α] [DecidableEq α] in
theorem dual_single (a : Angular.Weight p) (c : ℂ) :
    dualHom e q (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (-(a ∘ e),0) c :=
  AddMonoidAlgebra.mapDomain_single (f := (dualMap e q : Angular.Weight p → Weight α q))

theorem dual_denominator : dualHom e q (denominator p) = upperDual e q := by
  rw [denominator,map_prod,positive,upperDual,prod_filter,prod_filter]
  symm
  refine Fintype.prod_equiv (e.prodCongr e) _ _ fun a ↦ ?_
  rcases a with ⟨i,j⟩
  simp only [prodCongr_apply,Prod.map_fst,Prod.map_snd]
  split
  · rw [CompactCharacter.factor,map_sub,map_one,CompactCharacter.exp,dual_single,monomial]
    have he : -((Angular.box (e j) - Angular.box (e i)) ∘ e) = basic i - basic j := by
      funext a
      simp [Angular.box,basic]
    simp only [Prod.map_fst,Prod.map_snd,he]
  rfl

theorem dual_weyl (q : ℕ) (u : α → ℤ) (hu : decreasing e u) : DualWeyl e q u := by
  let a := u ∘ e.symm
  have ha : Antitone a := by
    intro i j hij
    exact hu _ _ (by simpa)
  have he : enum a = enum u := enum_comp e.symm u
  let L := enum u
  let V := typeOf p L
  have hv : V.Simple a := by
    change (typeOf p (enum u)).Simple a
    rw [← he]
    simpa only [domRow.exact ha] using CompactWeights.simple p (enum a)
  have hs (b : Angular.Weight p) (h : CompactCharacter.degree V b ≠ 0) : b ∈ box p L := by
    have hl : L.card = p := (enum_card u).trans ((Fintype.card_congr e).trans (Fintype.card_fin p))
    exact in_box hl b (by rw [← CompactWeights.multiplicity]; exact h)
  have h := congrArg (dualHom e q) (CompactCharacter.weyl hv hs)
  rw [map_mul,dual_denominator,CompactCharacter.character,CompactCharacter.series,map_sum,map_sum] at h
  simp only [dual_single] at h
  unfold DualWeyl dualUpper
  refine h.trans ?_
  symm
  refine Fintype.sum_equiv e.permCongr _ _ fun τ ↦ ?_
  rw [ε,Perm.sign_permCongr]
  congr 2
  funext i
  simp [CompactCharacter.shift,positions,delta,shiftedTarget,a]
  ring

end Upq.Aq.Pf.Refine
