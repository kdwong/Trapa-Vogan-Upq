import Upq.Aq.PrincipalAction

/-! # Reindexing the inducing characters of the paired lines -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Axial
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

variable {ρ : Perm (Fin n)} {γ' : Weight n} {ν' : Fin n → ℝ}
  {a : Axial p n h} {L : Space h}

theorem halfModulus_permute (ρ σ : Perm (Fin n)) (i : AllSlots n h) :
    halfModulus (ρ * σ) (slots ρ i) = halfModulus σ i := by
  rw [halfModulus,halfModulus,← Equiv.sum_comp (slots (h := h) ρ)
    (fun j ↦ if level (ρ * σ) (slots ρ i) < level (ρ * σ) j then (1:ℝ) else 0),
    ← Equiv.sum_comp (slots (h := h) ρ)
      (fun j ↦ if level (ρ * σ) j < level (ρ * σ) (slots ρ i) then (1:ℝ) else 0)]
  simp only [slots_level]

theorem Induced.reindex (F : Induced a σ (Fibre.principal σ γ ν L) M)
    (b : Axial p n h) (ρ : Perm (Fin n)) (hγ : ∀ i, γ' (ρ i) = γ i) (hν : ∀ i, ν' (ρ i) = ν i) :
    Nonempty (Induced b (ρ * σ) (Fibre.principal (ρ * σ) γ' ν' L) M) := by
  apply F.permute b ρ
  rintro (i|i) (j|j) <;> try rfl
  have he (k : Pos n) :
      Fibre.eigenvalue h (ρ * σ) γ' ν' (sumCongr ρ ρ k) =
        Fibre.eigenvalue h σ γ ν k := by
    rw [Fibre.eigenvalue,Fibre.eigenvalue,← halfModulus_permute ρ σ (Sum.inl k : AllSlots n h)]
    cases k <;> simp [hγ,hν]
  change Fibre.principal _ _ _ _ (.inl (sumCongr ρ ρ i)) (.inl (sumCongr ρ ρ j)) = _
  simp only [Fibre.principal,Equiv.apply_eq_iff_eq,he]

end Upq.Aq.Pf.Isotropic
end
