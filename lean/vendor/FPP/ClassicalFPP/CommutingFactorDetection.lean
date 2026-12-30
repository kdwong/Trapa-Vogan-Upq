import ClassicalFPP.FiniteDetectionSimpleModule

noncomputable section

namespace ClassicalFPP

variable {A B M : Type*} [Ring A] [Ring B] [Algebra ℂ B]
  [AddCommGroup M] [Module ℂ M] [Module A M] [Module B M]
  [IsScalarTower ℂ B M] [SMulCommClass A B M]

/-- In a jointly irreducible module, a nonzero operator commuting with the second
factor cannot annihilate a nonzero submodule for the first factor. -/
theorem exists_nonzero_image_of_commuting_actions
    (hX : ∀ S : Submodule ℂ M,
      (∀ a : A, ∀ x ∈ S, a • x ∈ S) →
      (∀ b : B, ∀ x ∈ S, b • x ∈ S) → S = ⊥ ∨ S = ⊤)
    (p : M →ₗ[B] M) (hp : p ≠ 0) (N : Submodule A M) (hN : N ≠ ⊥) :
    ∃ x ∈ N, p x ≠ 0 := by
  classical
  by_contra hn
  have hz (x : M) (hx : x ∈ N) : p x = 0 := by
    by_contra h
    exact hn ⟨x, hx, h⟩
  let S := Submodule.span B (N : Set M)
  have hA (a : A) (x : M) (hx : x ∈ S) : a • x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (N.smul_mem a hx)
    | zero => simpa only [smul_zero] using S.zero_mem
    | add x y _ _ hx hy => simpa only [smul_add] using S.add_mem hx hy
    | smul b x _ hx =>
      rw [smul_comm]
      exact S.smul_mem b hx
  have hker : S ≤ p.ker := Submodule.span_le.mpr hz
  rcases hX (S.restrictScalars ℂ) hA (fun b _ hx => S.smul_mem b hx) with hs | hs
  · obtain ⟨x, hx, hx₀⟩ := N.ne_bot_iff.mp hN
    have hm : x ∈ S.restrictScalars ℂ := Submodule.subset_span hx
    exact hx₀ (by simpa only [hs, Submodule.mem_bot] using hm)
  · apply hp
    apply LinearMap.ext
    intro x
    have hx : x ∈ S.restrictScalars ℂ := hs.symm ▸ Submodule.mem_top
    exact hker hx

variable [Algebra ℂ A] [IsScalarTower ℂ A M]

/-- A finite-dimensional image of a compact isotypic projection gives a simple
first-factor submodule in a fixed second-factor isotypic space. -/
theorem exists_simple_factor_of_commuting_detection
    (hX : ∀ S : Submodule ℂ M,
      (∀ a : A, ∀ x ∈ S, a • x ∈ S) →
      (∀ b : B, ∀ x ∈ S, b • x ∈ S) → S = ⊥ ∨ S = ⊤)
    (p : M →ₗ[B] M) (hp : p ≠ 0)
    (hpN : ∀ N : Submodule A M, ∀ x ∈ N, p x ∈ N)
    (F : Submodule A M) (hF : F ≠ ⊥)
    (E : Submodule ℂ F) [FiniteDimensional ℂ E]
    (hpE : ∀ x : F, (⟨p x.val, hpN F x.val x.property⟩ : F) ∈ E) :
    ∃ S : Submodule A F, IsSimpleModule A S := by
  letI : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hF
  apply exists_simple_submodule_of_finite_detection E
  intro N hN
  let N' := N.map F.subtype
  have hN' : N' ≠ ⊥ := by
    obtain ⟨x, hx, hx₀⟩ := N.ne_bot_iff.mp hN
    intro hz
    have hm : x.val ∈ N' := ⟨x, hx, rfl⟩
    have he : x.val = 0 := by simpa only [hz, Submodule.mem_bot] using hm
    exact hx₀ (Subtype.ext he)
  obtain ⟨x, hx, hpx⟩ := exists_nonzero_image_of_commuting_actions hX p hp N' hN'
  obtain ⟨y, hy, rfl⟩ := hx
  let z : F := ⟨p y.val, hpN F y.val y.property⟩
  have hzN : z ∈ N := by
    have hm : p y.val ∈ N' := hpN N' y.val ⟨y, hy, rfl⟩
    obtain ⟨u, hu, he⟩ := hm
    exact (Subtype.ext he : u = z) ▸ hu
  have hzE : z ∈ E := hpE y
  intro heq
  have hz : (⟨z, hzE⟩ : E) ∈ (N.restrictScalars ℂ).comap E.subtype := hzN
  have he : (⟨z, hzE⟩ : E) = 0 := by simpa only [heq, Submodule.mem_bot] using hz
  exact hpx (congrArg (fun u : E => (u.val.val : M)) he)

end ClassicalFPP
