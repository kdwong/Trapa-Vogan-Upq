import Upq.Aq.Coordinates

/-! # Attainment of the minimum compact norm -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {p q : ℕ}

private theorem integral_cost (μ : Dominant p q) : ∃ n : ℕ, μ.val.cost = n := by
  choose a ha using μ.property.2.2.1
  choose b hb using μ.property.2.2.2
  let z : ℤ := (∑ i, (a i + p - 1 - 2 * i.val) ^ 2) +
    ∑ j, (b j + q - 1 - 2 * j.val) ^ 2
  have hz : 0 ≤ z := by unfold z; positivity
  refine ⟨z.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hz, UnitaryWeight.cost]
  simp only [ha,hb,z]
  push_cast
  rfl

theorem UnitaryPair.exists_lowest (G : UnitaryPair p q) (T : Representations.{0} G.pair)
    (hc : T.IsHarishChandra) (hi : T.IsIrreducible) : ∃ μ, G.Lowest T μ := by
  classical
  obtain ⟨_,_,τ,_,_,ho⟩ := Aq.some_type (G := G) hc hi
  have h : ∃ n : ℕ, ∃ μ, G.Occurs T μ ∧ μ.val.cost = n := by
    obtain ⟨n,hn⟩ := integral_cost τ
    exact ⟨n,τ,ho,hn⟩
  obtain ⟨μ,hμ,hm⟩ := Nat.find_spec h
  refine ⟨μ,hμ,fun ρ hρ ↦ ?_⟩
  obtain ⟨n,hn⟩ := integral_cost ρ
  rw [hm,hn]
  exact_mod_cast Nat.find_min' h ⟨ρ,hρ,hn⟩

end Upq
end
