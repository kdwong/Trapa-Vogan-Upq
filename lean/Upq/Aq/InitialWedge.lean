import Upq.Aq.WedgeCorners

/-! # The determinant line of an initial segment of isotropic axes -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace InitialLines

def weight (σ : Perm (Fin q)) (k : ℕ) (i j : AllSlots q h) : ℂ :=
  if i = j ∧ level σ i < k then 1 else 0

/-- The wedge of the axes of level below k is an eigenline for the
parabolic. Projection onto this line intertwines the diagonal blocks. -/
theorem exists_line (a : Axial p q h) (G : UnitaryPair p q) (σ : Perm (Fin q)) (k : ℕ) :
    ∃ (T : Representations.{0} G.pair) (_ : FiniteDimensional ℂ T.V)
      (w : T.V) (f : T.V →ₗ[ℂ] ℂ), f w = 1 ∧
      (∀ i j, level σ i ≤ level σ j → a.units G T i j w = weight σ k i j • w) ∧
      ∀ i j, level σ i = level σ j → ∀ v, f (a.units G T i j v) = weight σ k i j * f v := by
  let e := Fintype.equivFinOfCardEq a.card
  let L := univ.filter (fun i ↦ level σ (e.symm i) < k)
  let S : Set.powersetCard (Fin (p+q)) L.card := ⟨L,rfl⟩
  obtain ⟨T,g,hg⟩ := defining_wedge G (Or.inl rfl) L.card
  let b := ((a.basis.reindex e).exteriorPower L.card).map g
  let r := fun (R : Set.powersetCard (Fin (p+q)) L.card) i ↦
    if e i ∈ R.val then (1:ℂ) else 0
  have hd (i R) : a.units G T i i (b R) = r R i • b R := by
    rw [show b R = g _ from Module.Basis.map_apply _ g R,Axial.units,hg,
      a.signed_wedge_basis e G (Or.inl rfl),map_smul]
    by_cases hm : e i ∈ R.val <;> simp [r,WeylTensor.shift,WeylTensor.slots,hm]
  have hr (R i) : r R i = 0 ∨ r R i = 1 := by unfold r; split <;> simp
  have hs (i) : r S i = if level σ i < k then 1 else 0 := by simp [r,S,L]
  refine ⟨T,g.finiteDimensional,b S,b.coord S,by simp,?_,?_⟩
  · intro i j hij
    by_cases he : i = j
    · subst j; rw [hd,hs]; simp [weight]
    rw [weight,if_neg (fun h ↦ he h.1),zero_smul]
    apply b.repr.injective
    ext R
    rw [map_zero,Finsupp.zero_apply]
    change b.coord R _ = 0
    by_contra hc
    obtain ⟨u,v,_⟩ := entry hd hr (a.bracket G T) he R S hc
    rw [hs] at u v
    by_cases hi : level σ i < k
    · rw [if_pos hi] at u
      exact one_ne_zero u
    rw [if_neg (not_lt.mpr ((le_of_not_gt hi).trans hij))] at v
    exact zero_ne_one v
  intro i j hij
  by_cases he : i = j
  · subst j; intro v; rw [coordinate hd,hs]; simp [weight]
  rw [weight,if_neg (fun h ↦ he h.1)]
  suffices (b.coord S).comp (a.units G T i j) = 0 by
    intro v
    rw [zero_mul]
    exact LinearMap.congr_fun this v
  apply b.ext
  intro R
  change b.coord S _ = 0
  by_contra hc
  obtain ⟨_,_,u,v⟩ := entry hd hr (a.bracket G T) he S R hc
  rw [hs,hij] at u
  rw [hs,u] at v
  exact one_ne_zero v

end InitialLines
end Upq.Aq.Pf.Isotropic
end
