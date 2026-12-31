import Upq.Aq.CompactDominance
import Upq.Aq.Virtual

/-! # Convex inequalities for weights dominated by the highest weight -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}
namespace CompactWeights

theorem enum_total (a : Fin n → ℤ) : (enum a).sum = ∑ i, a i := rfl

theorem inequalities (h : Dominated a b) (ha : Antitone a) (he : ∑ i, a i = ∑ i, b i) :
    (∀ t, tail (enum a) t ≤ tail (enum b) t) ∧
      (enum a = enum b ∨ energy (enum a) < energy (enum b)) := by
  constructor
  · intro t
    rw [tail,tail,enum_map,enum_map,enum_total,enum_total]
    exact h.positive_part ha t
  by_cases hab : a = b
  · exact .inl (congrArg enum hab)
  right
  rw [energy,energy,enum_map,enum_map,enum_total,enum_total]
  exact h.strict ha he hab

/-! ## The multiplicity of a torus weight in an irreducible compact type -/

def typeOf (n : ℕ) (L : Multiset ℤ) : Space n :=
  (Space.External.simple (domRow.anti n L)).choose

theorem simple (n : ℕ) (L : Multiset ℤ) : (typeOf n L).Simple (domRow n L) :=
  (Space.External.simple (domRow.anti n L)).choose_spec

def K (n : ℕ) (L E : Multiset ℤ) : ℂ :=
  (Module.finrank ℂ ((typeOf n L).weight (domRow n E)) : ℂ)

theorem highest (n : ℕ) (L : Multiset ℤ) : K n L L = 1 := by
  rw [K,Space.External.highestLine (simple n L),Nat.cast_one]

theorem support (hl : L.card = n) (he : E.card = n) (hk : K n L E ≠ 0) :
    E.sum = L.sum ∧ (∀ t, tail E t ≤ tail L t) ∧ (E = L ∨ energy E < energy L) := by
  have hp : 0 < Module.finrank ℂ ((typeOf n L).weight (domRow n E)) :=
    Nat.pos_of_ne_zero fun h ↦ hk (by rw [K,h,Nat.cast_zero])
  have := Module.finrank_pos_iff.mp hp
  obtain ⟨v,hv⟩ := exists_ne (0 : (typeOf n L).weight (domRow n E))
  have hn : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have ht := total (simple n L) v.property hn
  have hd : Dominated (domRow n E) (domRow n L) :=
    Space.External.dominance (simple n L) v.property hn
  have hc := inequalities hd (domRow.anti n E) ht
  rw [domRow.rearrange he,domRow.rearrange hl] at hc
  refine ⟨?_,hc⟩
  rwa [← enum_total,← enum_total,domRow.rearrange he,domRow.rearrange hl] at ht

theorem triangular (n : ℕ) : Triangular (K n) n :=
  ⟨fun L _ ↦ highest n L,fun _ _ hl he hk ↦ (support hl he hk).2⟩

theorem central (n : ℕ) (L E : Multiset ℤ)
    (hl : L.card = n) (he : E.card = n) (hk : K n L E ≠ 0) :
    E.sum = L.sum := (support hl he hk).1

end CompactWeights
end Upq.Aq.Pf

end
