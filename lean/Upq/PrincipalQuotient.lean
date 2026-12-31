import ClassicalFPP.PairKernels
import Upq.ParabolicParameters
import Upq.PrincipalMinimum

/-! # Identifying the quotient in Section 5.1 -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule CategoryTheory
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}

theorem UnitaryPair.some_quotient (hc : T.IsHarishChandra) {μ : Dominant p n}
    (ho : G.Occurs T μ) : Nonempty (G.SimpleQuotient T) := by
  obtain ⟨x,_,hx⟩ := G.exists_vector_of_occurs T ho
  exact G.simpleQuotient_of_nontrivial T hc (nontrivial_of_ne x 0 hx)

namespace UnitaryPair.Flag
variable {γ : Weight n} {ν : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (F : G.Flag T γ ν σ)

include F

/-- The compact restriction contains the lower type once for every
radial parameter, by Frobenius reciprocity. -/
theorem lower_occurs (ha : Antitone γ) : G.Occurs T (dominantLower p ha) := by
  obtain ⟨L,hl⟩ := Space.External.simple ha
  rw [G.occurs_iff_positive T F.hc,Upq.External.inducedMultiplicity F.hc F.compact L γ hl,
    Space.External.highestLine hl]
  exact Nat.one_pos

theorem lowest_iff (ha : Antitone γ) (hb : ∀ i, |γ i| ≤ ((p-n : ℕ):ℤ)) (μ : Dominant p n) :
    G.Lowest T μ ↔ μ = dominantLower p ha := by
  refine ⟨fun h ↦ F.minimum ha hb h.1 (h.2 _ (F.lower_occurs ha)),?_⟩
  rintro rfl
  refine ⟨F.lower_occurs ha,fun τ ht ↦ ?_⟩
  exact le_of_not_gt fun h ↦ (ne_of_lt h) (congrArg (fun m : Dominant p n ↦ m.val.cost)
    (F.minimum ha hb ht h.le))

/-- The unique lowest type generates the module, so its image in any
simple quotient is nonzero. -/
theorem lowest_quotients {d : ℕ} (hp : p = n+d)
    (ha : Antitone γ) (hb : ∀ i, |γ i| ≤ (d:ℤ)) (hν : ∀ i, 0 ≤ ν i) (hs : Antitone (ν ∘ σ)) :
    ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p ha) := by
  intro Z
  by_contra hn
  have ht := Upq.External.standardGeneration F hν hs _ Z.ker_stable (by
    intro μ hm x hx
    rw [F.lowest_iff ha (by simpa [hp] using hb)] at hm
    subst μ
    exact by_contra fun h ↦ hn ((G.occurs_iff_highest _ Z.hc _).mpr
      ⟨Z.map x,Z.intertwines.map_highest hx,h⟩))
  have := Z.simple.1
  obtain ⟨y,hy⟩ := exists_ne (0 : Z.Y.V)
  obtain ⟨x,rfl⟩ := Z.onto y
  exact hy (LinearMap.mem_ker.mp (ht.symm ▸ Submodule.mem_top))

end UnitaryPair.Flag
end Upq
end
