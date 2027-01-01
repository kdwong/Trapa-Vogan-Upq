import Upq.Aq.ThetaClassification
import Upq.Aq.LineSpectrum
import Upq.Aq.DesignatedType
import Upq.Aq.LanglandsEquivalence
import Upq.Aq.OuterLabels
import Upq.Aq.CompactMerge
import Upq.Aq.Cyclic
import Upq.Realization

/-! # The positive exponents and the remaining tempered parameter -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*m)}
  {X V : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ} {D E : Blocks} {d e : UnitaryBlockDatum p q}

/-- Ordinary Langlands uniqueness in the real-infinitesimal-character
case. The strictly positive GL(1,ℂ) characters are taken up to permutation.
The residual tempered factor is labelled by its lowest compact type. -/
axiom External.parameterUniqueness (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hc' : V.IsHarishChandra) (hi' : V.IsIrreducible)
    (hd : Blocks.Designated d G X) (he : Blocks.Designated e G V) :
    Nonempty (X ≅ V) ↔ Blocks.LanglandsEquivalent d e

/-- Description by the strictly positive characters and the residual
tempered datum. Zero exponents remain in the second multiset. -/
theorem External.langlands (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hc' : V.IsHarishChandra) (hi' : V.IsIrreducible)
    (hd : D.Labels G X) (he : E.Labels G V) :
    Nonempty (X ≅ V) ↔ D.positive = E.positive ∧ D.tempered = E.tempered := by
  obtain ⟨d,h,rfl⟩ := Blocks.labels_iff.mp hd
  obtain ⟨e,h',rfl⟩ := Blocks.labels_iff.mp he
  exact (External.parameterUniqueness hc hi hc' hi' h h').trans
    (Blocks.langlands_iff h.choose h'.choose)

namespace Blocks

/-! ## Compact parameters for the determinant representations -/

def detLabels (m : ℕ) (k : ℤ) : Blocks :=
  (string k m).map fun t ↦ point (2*t+1-m)

theorem compact_point (hD : D.Valid 0 m) {b : UnitaryBlock} (hb : b ∈ D) :
    b = point b.twiceContent := by
  have hz := Multiset.sum_eq_zero_iff.mp hD.1 _
    (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
  have hv := (hD.2.2.2 b hb).1
  obtain ⟨r,s,u,t,v⟩ := b
  change r = 0 at hz
  subst r
  have h : s = 1 ∧ t = .trapezoid := by
    cases t <;> simp [UnitaryBlock.IsValid] at hv ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := h
  rw [show v = fun _ ↦ 0 from funext fun i ↦ Fin.elim0 i]
  rfl

theorem det_labels_eq (hD : D.Valid 0 m) (hs : D.Coordinates (0+m) (string M m)) :
    D = detLabels m M := by
  let f := fun z : ℝ ↦ point ⌊2*z⌋
  have he := congrArg (Multiset.map f) hs
  rw [Multiset.map_bind,Multiset.map_map] at he
  have h₁ (b : UnitaryBlock) (hb : b ∈ D) :
      (b.signedCoordinateList : Multiset ℝ).map f = {id b} := by
    rw [compact_point hD hb]
    simp [UnitaryBlock.signedCoordinateList,UnitaryBlock.content,point,f]
    rw [show 2 * ((b.twiceContent:ℝ) / 2) = b.twiceContent by ring,Int.floor_intCast]
  have h₂ (t : ℤ) : f ((t:ℝ)+(1-((0+m:ℕ):ℝ))/2) = point (2*t+1-m) := by
    unfold f
    rw [show 2 * ((t:ℝ)+(1-((0+m:ℕ):ℝ))/2) = ((2*t+1-m:ℤ):ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [Multiset.bind_congr h₁,Multiset.bind_singleton,Multiset.map_id] at he
  exact he.trans (Multiset.map_congr rfl (fun t _ ↦ h₂ t))

theorem determinant_module (K : UnitaryPair 0 m) (_hm : 0 < 0+m) (k : ℤ) :
    (DetPower.line K k).IsHarishChandra ∧ (detLabels m k).Labels K (DetPower.line K k) := by
  have hc := DetPower.line_hc K k
  have hs : Spectrum K (DetPower.line K k) (string k m) := by
    simpa only [zero_add] using DetPower.line_spectrum K k
  obtain ⟨D,hD,hS⟩ := External.labels hc (DetPower.line_irreducible K k) hs
  exact ⟨hc,det_labels_eq hD.1 hS ▸ hD⟩

theorem determinant_labels (K : UnitaryPair 0 m) (hm : 0 < 0+m) (k : ℤ) :
    (detLabels m k).Labels K (DetPower.line K k) :=
  (determinant_module K hm k).2

/-! ## Restoring the contents of a three-part partition -/

def restore (D : Blocks) (t : ℤ) : Blocks :=
  D.map fun b ↦ { b with twiceContent := b.twiceContent + t }

def earlier (A B : Blocks) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, b.twiceContent < a.twiceContent

theorem restore_first (N m : ℕ) (M : ℤ) :
    (detLabels m M).restore (↑(N+m : ℕ)) = (highEnd N m M).map point := by
  simp only [detLabels,highEnd,string,restore,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  change point _ = point _
  congr 1
  simp only [Function.comp_apply,point]
  omega

theorem restore_last (N m : ℕ) (M : ℤ) :
    (detLabels m (-M)).restore (-(↑(N+m : ℕ))) = (lowEnd N m M).map point := by
  simp only [detLabels,lowEnd,string,restore,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  change point _ = point _
  congr 1
  simp only [Function.comp_apply,point]
  omega

theorem partition_data (hv : D.Valid p q) (hs : D.Coordinates (p+q) L)
    (hg : Gaps (p+q) M L) (m : ℕ) :
    let A := (detLabels m M).restore (↑(p+q+m : ℕ))
    let B := (detLabels m (-M)).restore (-(↑(p+q+m : ℕ)))
    A.earlier D ∧ D.earlier B ∧ A.earlier B ∧
      (A+D+B).Valid p (q+2*m) ∧ A+D+B = ends (p+q) m M + D := by
  dsimp only
  rw [restore_first,restore_last]
  obtain ⟨h₁,h₂⟩ := separated (m := m) hv hs hg
  have he : (highEnd (p+q) m M).map point + D + (lowEnd (p+q) m M).map point =
      ends (p+q) m M + D := by rw [ends,Multiset.map_add,add_right_comm]
  refine ⟨?_,?_,?_,he.symm ▸ extend_valid hv hs hg,he⟩
  · intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp ha
    exact h₁ t ht b hb
  · intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hb
    exact h₂ t ht a ha
  intro a ha b hb
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hb
  exact outer_bounds hg.1 t ht u hu

end Blocks

end Upq.Aq

end
