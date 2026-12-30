import Upq.Aq.RangeTheorems
import Upq.Aq.Support
import Upq.Aq.CompactMerge

/-! # Removing the two exterior factors of Section 30 -/

noncomputable section
open ClassicalFPP

namespace Upq.Aq
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {H : UnitaryPair p (q+2*p)} {Y : Representations.{0} H.pair} {M : ℤ}
  {A B C : Columns} {L : Multiset ℤ} {x y : Row}

theorem Parts.merge (h : Parts (p+q) p M L A B C) (hp : 0 < p)
    (hA : Signature A 0 p) (hB : Signature B p q) (hC : Signature C 0 p)
    (hf : Fair (A ++ B ++ C)) (hi : Induces H (A ++ B ++ C) Y) :
    Induces H (surround 0 p (by omega) M (shift (-(p : ℤ)) B)) Y := by
  have hm : 0 < 0+p := by omega
  let c := outside 0 p hm (-M)
  have ht : Signature (A ++ B ++ C ++ []) p (q+2*p) := by
    simp only [Signature,upper_append,lower_append,upper_nil,lower_nil,hA.1,hA.2,hB.1,hB.2,hC.1,hC.2]
    omega
  have hi₁ := (merge_compact (H := H) (Y := Y) (A ++ B) [] hm (.inl rfl)
    hC hf.append.2 (by rw [zero_add]; exact h.right : entries C = string (-M) (0+p)) ht).mp
      (by simpa using hi)
  have hi₂ : Induces H (A ++ (B ++ [c])) Y := by
    simpa [c,List.append_assoc] using hi₁
  have hs : Signature ([] ++ A ++ (B ++ [c])) p (q+2*p) := by
    simp only [Signature,upper_append,lower_append,upper_nil,lower_nil,hA.1,hA.2,hB.1,hB.2,
      upper_cons,lower_cons,c,outside]
    omega
  have hleft : entries A = string (M + (↑(p+q+p) : ℤ)) (0+p) := by
    rw [zero_add]; exact h.left
  have ht' := (merge_compact (H := H) (Y := Y) [] (B ++ [c]) hm (.inl rfl)
    hA hf.append.1.append.1 hleft hs).mp (by simpa using hi₂)
  simpa only [surround,rank_shift,hB.rank_eq,Nat.zero_add,shift_twice,add_neg_cancel,shift_zero,
    List.nil_append,List.append_assoc] using ht'

theorem Parts.retract (G : UnitaryPair p q) (h : Parts (p+q) p M L A B C) (hp : 0 < p)
    (hA : Signature A 0 p) (hB : Signature B p q) (hC : Signature C 0 p)
    (hf : Fair (A ++ B ++ C)) (hi : Induces H (A ++ B ++ C) Y) (hn : Nontrivial Y.V) :
    ∃ V : Representations.{0} G.pair, V.IsHarishChandra ∧ V.IsIrreducible ∧
      Spectrum G V L ∧ Presentation G V ∧ LowerExtension G H M V Y := by
  have hs := hB.shift (-(p : ℤ))
  have hf' := hf.append.1.append.2.shift (-(p : ℤ))
  have he := h.merge hp hA hB hC hf hi
  obtain ⟨V,hv,hz,hj⟩ :=
    (surround_iff (m := 0) (n := p) G M (by omega) (by omega) (by omega) rfl hs
      hf'.admissible hn).mp he
  obtain ⟨hc,hirr⟩ := External.mediocre hs hf'.admissible hz hv
  have hl := hz.spectrum
  rw [shifted_back h.mid] at hl
  exact ⟨V,hc,hirr,hl,⟨hv,_,hs,hf',hz⟩,hp,hj⟩

theorem retract (G : UnitaryPair p q) (hp : 0 < p) (hL : L.card = p+q)
    (hlen : y.length = q) (hl : Large p q x y L M)
    (he : Spectrum H Y (enlarged (p+q) p M L)) (ho : Occurs H Y x (wide p M y))
    (h : Presentation H Y) :
    ∃ V : Representations.{0} G.pair, V.IsHarishChandra ∧ V.IsIrreducible ∧
      Spectrum G V L ∧ Presentation G V ∧ LowerExtension G H M V Y := by
  obtain ⟨hn,J,hj,hf,hi⟩ := h
  have hs := hi.support ho
  have hJ := hi.spectrum
  have heq := Spectrum.unique hn hJ he
  obtain ⟨A,B,C,rfl,hd,hA,hB,hC,_⟩ := hl.decompose hL hlen hj heq hf hs
  exact hd.retract G hp hA hB hC hf hi hn

end Upq.Aq
