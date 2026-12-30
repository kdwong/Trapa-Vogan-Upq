import Upq.Aq.Exterior
import Upq.Aq.CompactRows

/-! # The row of an exterior factor

A necessary consequence of the Blattner formula (115) is that some
permuted weight occurs in the tensor product on its right hand side.
The theorem below uses only the central weights of its monomials. -/

namespace Upq.Aq

def Supported (J : Columns) (x y : Row) : Prop :=
  ∃ (u v : Row), ∃ σ τ, Row.Dot x u σ ∧ Row.Dot y v τ ∧
    Raised (inducing J 0) (totals J u v)

variable {x y u v : Row} {A B C J : Columns} {M b d : ℤ} {a N : ℕ} {L : Multiset ℤ}

theorem left_charge (h : Raised (inducing (A ++ B) 0) (totals (A ++ B) u v)) :
    charge A (rank B) ≤ (u.take (upper A)).sum + (v.take (lower A)).sum := by
  have ht := h.le (antitone_left A.length)
  rwa [eval_left,eval_left,(charges A B).1,(block_traces A B u v).1] at ht

theorem right_charge (h : Raised (inducing (A ++ B) 0) (totals (A ++ B) u v)) :
    ((u.drop (upper A)).take (upper B)).sum + ((v.drop (lower A)).take (lower B)).sum ≤
      charge B 0 := by
  have ht := h.le (antitone_right A.length)
  rwa [eval_right,eval_right,(charges A B).2,(block_traces A B u v).2,neg_le_neg_iff] at ht

theorem all_lower {r s : ℕ} (hr : r + s = a) (hd : 0 ≤ d)
    (hm : b + a * d < M) (h : a * M ≤ r * b + s * (M + d)) : r = 0 := by
  by_contra hr'
  have he : (r : ℤ) + s = a := by exact_mod_cast hr
  have hl : (s : ℤ)*d ≤ a*d := mul_le_mul_of_nonneg_right (by omega) hd
  have hb : b < M := by have := mul_nonneg (Int.natCast_nonneg a) hd; omega
  have hx := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ r by omega) (sub_nonneg.mpr hb.le)
  rw [← he] at h
  linarith

theorem Parts.lower_exterior (h : Parts N a M L A B C) (hm : 0 < M)
    (hx : Row.Bound x b) (hb : 0 ≤ b) (hy : Row.Bound y (M + a))
    (hl : b + x.length + a * ((a : ℤ) + y.length) < M)
    (hs : Supported (A ++ B ++ C) x y) : upper A = 0 ∧ upper C = 0 := by
  obtain ⟨u,v,σ,τ,hu,hv,ht⟩ := hs
  have H := hu.bound hx
  have K := hv.bound hy
  rw [add_assoc] at K
  have h₁ : 0 ≤ b + x.length := by omega
  have h₂ : 0 ≤ M + ((a : ℤ) + y.length) := by omega
  obtain ⟨hA,_,hC⟩ := h.ranks
  rw [rank_eq] at hA hC
  obtain ⟨el,er⟩ := h.exterior_charges
  constructor
  · rw [List.append_assoc] at ht
    apply all_lower hA (by omega) hl
    have t := left_charge ht
    rw [el] at t
    apply t.trans
    simpa only [List.drop_zero] using
      add_le_add (H.part h₁ 0 (upper A)).2 (K.part h₂ 0 (lower A)).2
  · apply all_lower hC (by omega) hl
    have t := right_charge ht
    rw [er,mul_neg] at t
    have z := add_le_add (H.part h₁ (upper (A ++ B)) (upper C)).1
      (K.part h₂ (lower (A ++ B)) (lower C)).1
    omega

theorem strip (hg : Gaps N M L) (hn : L.card = N) (he : entries J = enlarged N a M L)
    (hf : Fair J) (hx : Row.Bound x b) (hb : 0 ≤ b) (hy : Row.Bound y (M + a))
    (hl : b + x.length + a * ((a : ℤ) + y.length) < M) (hs : Supported J x y) :
    ∃ A B C : Columns, J = A ++ B ++ C ∧ Parts N a M L A B C ∧
      upper A = 0 ∧ upper C = 0 ∧ Fair (shift (-(a : ℤ)) B) ∧
        entries (shift (-(a : ℤ)) B) = L := by
  obtain ⟨A,B,C,rfl,ha,hm,hc⟩ := split_enlarged hg hf he
  have hp : Parts N a M L A B C := ⟨ha,hm,hc,hn⟩
  obtain ⟨hA,hC⟩ := hp.lower_exterior hg.1 hx hb hy hl hs
  exact ⟨A,B,C,rfl,hp,hA,hC,hf.append.1.append.2.shift _,shifted_back hm⟩

end Upq.Aq
