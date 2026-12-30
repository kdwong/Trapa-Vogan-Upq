import Upq.Aq.CyclicFactor
import Upq.Aq.UpperMultiplicity
import Upq.Aq.UpperEnlargement
import Upq.Aq.ProductSpectrum

/-! # The two exterior strings on the upper side -/

noncomputable section
open ClassicalFPP Multiset
namespace Upq.Aq
open Angular

variable {p q m h : ℕ} {L : Multiset ℤ} {T : Rows}
    {G : UnitaryPair p q} {H : UnitaryPair (p+2*m) q}
    {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair}

theorem upper_spectrum :
    enlarged (p+q) m (-(q:ℤ)) L = string ((p:ℤ)+m) m +
      (translateEntries m L + string q m) := by
  simp [enlarged,raise,translateEntries,add_assoc,add_comm,add_left_comm]

theorem window_exists (p q : ℕ) (L : Multiset ℤ) :
    ∃ m h : ℕ, q < m ∧ p+2*m = q+h ∧ Window q h (enlarged (p+q) m (-(q:ℤ)) L) := by
  obtain ⟨n,hn⟩ := gaps_exist 0 L
  let m := n.toNat + q + 1
  have h := (hn n le_rfl).2
  refine ⟨m,p+2*m-q,by omega,by omega,?_⟩
  rw [upper_spectrum]
  intro x hx
  simp only [mem_add,mem_string,translateEntries,mem_map] at hx
  rcases hx with hx|(⟨z,hz,rfl⟩|hx)
  · omega
  · have := h z hz
    omega
  · omega

theorem outer_union (hp : p ≤ q) (hm : q < m) (hh : p+2*m = q+h) :
    string ((p:ℤ)+m) m + string q m =
      string ((p:ℤ)+m) (q-p) + string q h := by
  let k := p+m-q
  have h₁ : q+(k:ℤ) = (p:ℤ)+m := by omega
  have h₂ : k+(q-p) = m := by omega
  have h₃ : k+m = h := by omega
  have a := string_add (q:ℤ) k (q-p)
  have b := string_add (q:ℤ) k m
  rw [h₁,h₂] at a
  rw [h₁,h₃] at b
  rw [a,b]
  ac_rfl

theorem restore_endpoints (hp : p ≤ q) (hm : q < m) (hh : p+2*m = q+h)
    (he : enlarged (p+q) m (-(q:ℤ)) L =
      translateEntries (-(-((p:ℤ)+m))) (endpoints T) + string q h) :
    endpoints T = translateEntries (-(p:ℤ)) L + string 0 (q-p) := by
  rw [upper_spectrum,← add_assoc,add_right_comm,outer_union hp hm hh,add_right_comm,
    neg_neg] at he
  have hx := add_right_cancel he
  apply translateEntries_inj ((p:ℤ)+m)
  rw [← hx,translateEntries_add,translate_twice,translate_string,zero_add,neg_add_cancel_left,
    add_comm]

/-- Every compact type of an upper enlargement has finite multiplicity.
No finite length assumption on the derived module is needed. -/
theorem UpperExtension.admissible (he : UpperExtension G H X Y) (hc : X.IsHarishChandra) :
    FiniteTypeMultiplicities Y.coaction := by
  obtain ⟨hn,hm,P,Z,h,⟨a⟩⟩ := he
  obtain ⟨C⟩ := Relative.product_coordinates h
  exact C.admissible hc P.N.degree a

theorem UpperExtension.spectrum (he : UpperExtension G H X Y) (hl : Spectrum G X L) :
    Spectrum H Y (enlarged (p+q) m (-(q:ℤ)) L) := by
  obtain ⟨_,_,he⟩ := he
  exact he.spectrum hl

/-- Twice the origin of the lattice c + ℤ of (111). -/
def origin (p q : ℕ) : ℤ := (p:ℤ) - q + 1

/-- An enlargement in any common window. The cyclic submodule has
the full invariant space and finite compact multiplicities. -/
theorem upper_factor (hm : q < m) (hh : p+2*m = q+h)
    (hw : Window q h (enlarged (p+q) m (-(q:ℤ)) L))
    (hn : 0 < p+q) (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hl : Spectrum G X L) (hu : Nontrivial (W G X).V) :
    ∃ (H : UnitaryPair (p+2*m) q) (V : Representations.{0} H.pair) (T : Rows),
      Nonempty ((W G X).Change (W H V) 0) ∧ T.card = q ∧
      enlarged (p+q) m (-(q:ℤ)) L =
        translateEntries (-(-((p:ℤ)+m))) (endpoints T) + string (q:ℤ) h ∧
      ∀ A : Order q, A.Presents T → Nonempty (LargeFlag H V A (origin p q)) := by
  obtain ⟨H⟩ := Upq.External.standardPair (p+2*m) q
  obtain ⟨Y,he⟩ := extension_exists (m := m) (n := 0) (-(q:ℤ))
    hn (by omega) G H X
  have hu' : UpperExtension G H X Y := ⟨hn,by omega,he⟩
  have hℓ := hu'.spectrum hl
  obtain ⟨e⟩ := hu'.coefficients
  have hs := e.symm.simple (simple hc hi hu)
  have hr : origin p q + 2*(-((p:ℤ)+m)) = 1 - (p+2*m+q:ℕ) := by unfold origin; omega
  obtain ⟨U,hU,hlU,⟨g⟩⟩ := Multiplicities.cyclic_factor (hu'.admissible hc) hs hℓ
  obtain ⟨V,T,⟨f⟩,ht,_,hev,hF⟩ := factor hU (g.symm.simple hs) hlU hh hw hr
  let k : (W G X).Change (W H U) 0 := e.symm.comp g.symm (by simp)
  exact ⟨H,V,T,⟨k.comp f (by simp)⟩,ht,hev,hF⟩

/-- The representation and endpoint assertions of Proposition 21.5,
in the range p ≤ q. The list is written with origin c. -/
theorem upper_list (hp : p ≤ q) (hn : 0 < p+q)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hl : Spectrum G X L) (hu : UpperFixed G X) :
    ∃ (p' : ℕ) (H : UnitaryPair p' q) (V : Representations.{0} H.pair) (T : Rows),
      Nonempty ((W G X).Change (W H V) 0) ∧ T.card = q ∧
      endpoints T = translateEntries (-(p:ℤ)) L + string 0 (q-p) ∧
      ∀ A : Order q, A.Presents T → Nonempty (LargeFlag H V A (origin p q)) := by
  obtain ⟨m,h,hm,hh,hw⟩ := window_exists p q L
  obtain ⟨H,V,T,e,ht,hev,hF⟩ := upper_factor hm hh hw hn hc hi hl (hu.nontrivial hc)
  exact ⟨_,H,V,T,e,ht,restore_endpoints hp hm hh hev,hF⟩

end Upq.Aq
