import Upq.TensorEntries

/-! # Permuting the defining factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} (L : Space n)

def shuffle (σ : Perm (Fin d)) : Module.End ℂ (L.power d).V :=
  L.fill fun a ↦ L.entry (a ∘ σ)

theorem entry_shuffle (σ : Perm (Fin d)) (x : (L.power d).V) (a : Indices d n) :
    L.entry a (L.shuffle σ x) = L.entry (a ∘ σ) x := L.entry_fill _ _ _

theorem shuffle_product (σ τ : Perm (Fin d)) (x : (L.power d).V) :
    L.shuffle σ (L.shuffle τ x) = L.shuffle (σ * τ) x := by
  apply L.entries_ext
  intro a
  rw [entry_shuffle,entry_shuffle,entry_shuffle]
  rfl

@[simp] theorem shuffle_one (x : (L.power d).V) : L.shuffle 1 x = x := by
  apply L.entries_ext
  intro a
  rw [entry_shuffle]
  rfl

theorem shuffle_inner (σ : Perm (Fin d)) (x y : (L.power d).V) :
    ⟪L.shuffle σ x,L.shuffle σ y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [L.power_inner,L.power_inner x y]
  simp only [entry_shuffle]
  exact (σ.symm.arrowCongr (Equiv.refl (Fin n))).sum_comp
    (fun a ↦ ⟪L.entry a x,L.entry a y⟫_ℂ)

theorem shuffle_equiv (σ : Perm (Fin d)) (i j : Fin n) (x : (L.power d).V) :
    (L.power d).E i j (L.shuffle σ x) = L.shuffle σ ((L.power d).E i j x) := by
  apply L.entries_ext
  intro a
  rw [entry_unit,entry_shuffle,entry_shuffle,entry_unit]
  congr 1
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro k _
  rw [entry_shuffle,Function.update_comp_eq_of_injective _ σ.injective]
  rfl

def permuteFactors (σ : Perm (Fin d)) : (L.power d).Embedding (L.power d) where
  f := L.shuffle σ
  isometry := L.shuffle_inner σ
  equiv := L.shuffle_equiv σ

theorem shuffle_weight (σ : Perm (Fin d)) {γ : Weight n} {x : (L.power d).V}
    (hx : x ∈ (L.power d).weight γ) : L.shuffle σ x ∈ (L.power d).weight γ :=
  (L.permuteFactors σ).weight hx

end Upq.Angular.Space
