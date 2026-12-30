import ClassicalFPP.ExternalTensorMultiplicities

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {G H V W ι κ : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  {Z : κ → Type*} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]
  [∀ j, FiniteDimensional ℂ (Z j)]
  (τ : (i : ι) → Representation ℂ G (U i))
  (σ : (j : κ) → Representation ℂ H (Z j))
  (ρ : Representation ℂ G V) (π : Representation ℂ H W)

/-- The compact types on the product, indexed by pairs of factor types. -/
def externalTensorTypes (i : ι × κ) :=
  Representation.tprod ((τ i.1).comp (MonoidHom.fst G H))
    ((σ i.2).comp (MonoidHom.snd G H))

/-- Lowest types for a positive weighted sum of factor norms are exactly pairs
of lowest factor types, including every equality among minimizers. -/
theorem isLowest_externalTensor_iff (c : ι → ℝ) (d : κ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ι) (j : κ) :
    IsLowest (externalTensorTypes τ σ)
      (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H)))
      (fun ij => a * c ij.1 + b * d ij.2) (i, j) ↔
        IsLowest τ ρ c i ∧ IsLowest σ π d j := by
  have ho (k : ι) (l : κ) :
      Occurs (externalTensorTypes τ σ (k, l))
        (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H))) ↔
        Occurs (τ k) ρ ∧ Occurs (σ l) π := occurs_externalTensor_iff (τ k) (σ l) ρ π
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨hi, hj⟩ := (ho i j).mp h
    refine ⟨⟨hi, fun k hk => ?_⟩, ⟨hj, fun l hl => ?_⟩⟩
    · have hle := hm (k, j) ((ho k j).mpr ⟨hk, hj⟩)
      exact le_of_mul_le_mul_left ((add_le_add_iff_right (b * d j)).mp hle) ha
    · have hle := hm (i, l) ((ho i l).mpr ⟨hi, hl⟩)
      exact le_of_mul_le_mul_left ((add_le_add_iff_left (a * c i)).mp hle) hb
  · rintro ⟨⟨hi, hci⟩, ⟨hj, hdj⟩⟩
    refine ⟨(ho i j).mpr ⟨hi, hj⟩, ?_⟩
    rintro ⟨k, l⟩ hkl
    obtain ⟨hk, hl⟩ := (ho k l).mp hkl
    exact add_le_add (mul_le_mul_of_nonneg_left (hci k hk) ha.le)
      (mul_le_mul_of_nonneg_left (hdj l hl) hb.le)

end ClassicalFPP
