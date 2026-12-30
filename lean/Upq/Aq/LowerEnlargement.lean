import Upq.Aq.ThreeRows
import Upq.Aq.OuterSupport

/-! # Two occurring types for the induction on the lower side -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq

variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {H : UnitaryPair p (q+2*p)} {Y : Representations.{0} H.pair}
  {x y : Row} {M d : ℤ} {L : Multiset ℤ}

def wide (p : ℕ) (M : ℤ) (y : Row) : Row :=
  Row.triple (List.replicate p (M+p)) y (List.replicate p (-(M+p)))

/-- A single choice of M suffices for both types and the estimate of
the exterior central weights. -/
structure Large (p q : ℕ) (x y : Row) (L : Multiset ℤ) (M : ℤ) : Prop where
  gaps : Gaps (p+q) M L
  small : Row.Bound y (M+p)
  top : ∃ d : ℤ, 0 ≤ d ∧ Row.Bound x d ∧
    d + x.length + p * ((p : ℤ) + (q+2*p : ℕ)) < M

theorem large_exists (p q : ℕ) (x y : Row) (L : Multiset ℤ) :
    ∃ n : ℤ, ∀ M ≥ n, Large p q x y L M := by
  obtain ⟨a,h⟩ := gaps_exist (p+q) L
  obtain ⟨d,hd,hx⟩ := x.bound
  obtain ⟨e,_,hy⟩ := y.bound
  refine ⟨max (max a e) (d + x.length + p * ((p : ℤ) + (q+2*p : ℕ)) + 1),fun M hm ↦
    ⟨h M (by omega),hy.mono (by omega),d,hd,hx,by omega⟩⟩

theorem Large.wide_bound (h : Large p q x y L M) :
    Row.Bound (wide p M y) (M+p) := by
  have := h.gaps.1
  intro z hz
  simp only [wide, Row.triple, List.mem_append,List.mem_replicate] at hz
  rcases hz with (⟨_,rfl⟩|hz)|⟨_,rfl⟩
  · omega
  · exact h.small z hz
  · omega

/-- The occurrence from degree zero in (138) and the occurrence with
trivial upper row from the two complementary partitions. -/
theorem Euler.enlarge (h : Euler G X H Y (M+p)) (ho : Occurs G X x y)
    (hl : Large p q x y L M) :
    Occurs H Y x (wide p M y) ∧ UpperFixed H Y := by
  have hm : 0 ≤ M + (p : ℤ) := by have := hl.gaps.1; omega
  constructor
  · simpa [Row.target,Row.bump,wide] using h.contributes ho.constant hm hl.small
  · obtain ⟨l,r,hc⟩ := ho.cancel
    apply (h.contributes hc hm hl.small).fixed
    exact fun _ ha ↦ (List.mem_replicate.mp ha).2

/-- Separation, determination of the two exterior rows and restoration
of the ordered middle strings. -/
theorem Large.decompose (h : Large p q x y L M) (hL : L.card = p+q)
    (hy : y.length = q) {J : Columns} (hj : Signature J p (q+2*p))
    (he : entries J = enlarged (p+q) p M L)
    (hf : Fair J) (hw : Supported J x (wide p M y)) :
    ∃ A B C : Columns, J = A ++ B ++ C ∧ Parts (p+q) p M L A B C ∧
      Signature A 0 p ∧ Signature B p q ∧ Signature C 0 p ∧
      Fair (shift (-(p : ℤ)) B) ∧ entries (shift (-(p : ℤ)) B) = L := by
  obtain ⟨d,hd,hx,hb⟩ := h.top
  have hlen : (wide p M y).length = q+2*p := by
    simp only [wide,Row.triple,List.length_append,List.length_replicate,hy]
    omega
  obtain ⟨A,B,C,rfl,hp,hA,hC,hm,hl⟩ :=
    strip h.gaps hL he hf hx hd h.wide_bound (by rw [hlen]; exact hb) hw
  refine ⟨A,B,C,rfl,hp,?_,?_,?_,hm,hl⟩
  all_goals
    have hr := hp.ranks
    simp only [rank_eq,Signature,upper_append,lower_append] at hr hj ⊢
    omega

end Upq.Aq
