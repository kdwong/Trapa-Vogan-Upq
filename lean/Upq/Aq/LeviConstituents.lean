import Upq.Aq.LeviCharacters

/-! # Independence of the Euler class from a realization of the Levi character -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}

inductive Constituents (P : Parabolic G I) : ℕ → RingOf (Fin (p+q)) → Virtual G → Prop
  | nil : Constituents P 0 0 0
  | cons {n D F A B} (ha : Factor P D A) (hb : Constituents P n F B) :
      Constituents P (n+1) (D+F) (A+B)

namespace Constituents
variable {m n : ℕ} {F H : RingOf (Fin (p+q))} {A C : Virtual G}

theorem add (h : Constituents P m F A) (g : Constituents P n H C) :
    Constituents P (m+n) (F+H) (A+C) := by
  induction h with
  | nil => simpa using g
  | cons ha _ ih =>
    rw [Nat.succ_add,add_assoc,add_assoc]
    exact .cons ha ih

theorem nonneg (h : Constituents P m F A) (x) : 0 ≤ F.coeff x := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact add_nonneg (ha.weights.1 x) ih

theorem positive (h : Constituents P (n+1) F A) : ∃ x, 0 < F.coeff x := by
  cases h with
  | cons ha hb =>
    obtain ⟨x,hx⟩ := ha.weights.2
    refine ⟨x,?_⟩
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact add_pos_of_pos_of_nonneg hx (hb.nonneg x)

theorem take (h : Constituents P m F A) {x} (hx : 0 < F.coeff x) :
    ∃ k D B E V, m = k+1 ∧ Factor P D B ∧ 0 < D.coeff x ∧ Constituents P k E V ∧
      F = D + E ∧ A = B + V := by
  induction h with
  | nil => simp at hx
  | @cons n D F A B ha hb ih =>
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hx
    by_cases hd : 0 < D.coeff x
    · exact ⟨n,D,A,F,B,rfl,ha,hd,hb,rfl,rfl⟩
    obtain ⟨k,E,C,H,V,rfl,hc,he,hv,rfl,rfl⟩ := ih (by omega)
    exact ⟨_,E,C,_,_,rfl,hc,he,.cons ha hv,add_left_comm _ _ _,add_left_comm _ _ _⟩

theorem top (h : Constituents P m F A) {x} (hx : 0 < F.coeff x)
    (hmax : ∀ y, 0 < F.coeff y → score y ≤ score x) :
    ∃ k D B E V, m = k+1 ∧ Factor P D B ∧ 0 < D.coeff x ∧
      (∀ y, 0 < D.coeff y → score y ≤ score x) ∧
      Constituents P k E V ∧ F = D + E ∧ A = B + V := by
  obtain ⟨k,D,B,E,V,hm,hb,hd,hv,rfl,rfl⟩ := h.take hx
  refine ⟨k,D,B,E,V,hm,hb,hd,fun y hy ↦ hmax y ?_,hv,rfl,rfl⟩
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact add_pos_of_pos_of_nonneg hy (hv.nonneg y)

theorem unique (h : Constituents P m F A) (g : Constituents P n F C) : A = C := by
  induction m generalizing n F A C with
  | zero =>
    cases h
    cases n with
    | zero => cases g; rfl
    | succ n =>
      obtain ⟨x,hx⟩ := g.positive
      simp at hx
  | succ m ih =>
    obtain ⟨z,hz⟩ := h.positive
    obtain ⟨x,hx,hm⟩ := exists_max_image F.coeff.support score
      ⟨z,Finsupp.mem_support_iff.mpr hz.ne'⟩
    have hp := lt_of_le_of_ne (h.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have ht (y) (hy : 0 < F.coeff y) := hm y (Finsupp.mem_support_iff.mpr hy.ne')
    obtain ⟨k,D,B,E,U,hk,hb,hd,hD,hu,he,rfl⟩ := h.top hp ht
    obtain ⟨l,J,T,L,V,_,ht,hj,hJ,hv,hl,rfl⟩ := g.top hp ht
    obtain ⟨rfl,rfl⟩ := hb.equal_of_maximal ht hd hj hD hJ
    obtain rfl := Nat.succ.inj hk
    obtain rfl := add_left_cancel (he.symm.trans hl)
    exact congrArg (B + ·) (ih hu hv)

end Constituents
end Upq.Aq.Pf.WeylTensor
end
