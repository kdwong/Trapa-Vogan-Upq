import Upq.JointSolve

/-! # Solving a translated equation by matching all the powers of two operators -/

noncomputable section
open LinearMap
namespace Upq.Hermitian
variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem matched_powers {P A : Module.End ℂ V} {Q B : Module.End ℂ W} {c : ℂ}
    {S : Submodule ℂ V} {T : Submodule ℂ W} (f : I → V) (g : I → W)
    (φ : I → V →ₗ[ℂ] ℂ) (ψ : I → W →ₗ[ℂ] ℂ)
    (hf : ∀ i (m : ℕ), (P^m) (f i) ∈ S) (hg : ∀ i (m : ℕ), (Q^m) (g i) ∈ T)
    (he : ∀ i j (m : ℕ), φ j ((P^m) (f i)) = ψ j ((Q^m) (g i)))
    (hk : ∀ p ∈ S, ∀ w ∈ T, (∀ j, φ j p = ψ j w) → A (P p + c • p) = 0 →
      B (Q w + c • w) = 0 → A p = 0 ∧ B w = 0)
    (i : I) : ∃ p ∈ S, A (P p + c • p) = A (f i) := by
  let t : I × ℕ → V × W := fun j ↦ ((P^j.2) (f j.1),(Q^j.2) (g j.1))
  let R := Submodule.span ℂ (Set.range t)
  let D := P.prodMap Q + c • (1 : Module.End ℂ (V × W))
  have hs (j : I × ℕ) : D (t j) ∈ R := by
    have ht (k) : t k ∈ R := Submodule.subset_span (Set.mem_range_self _)
    have ht' : P.prodMap Q (t j) = t (j.1,j.2+1) := by
      simp only [t,prodMap_apply,pow_succ',Module.End.mul_apply]
    rw [show D (t j) = P.prodMap Q (t j) + c • t j from rfl,ht']
    exact R.add_mem (ht _) (R.smul_mem _ (ht _))
  have hr (x : V × W) (hx : x ∈ R) : x.1 ∈ S ∧ x.2 ∈ T ∧ ∀ j, φ j x.1 = ψ j x.2 := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨⟨j,k⟩,rfl⟩ := h
      exact ⟨hf j k,hg j k,fun l ↦ he j l k⟩
    | zero => exact ⟨S.zero_mem,T.zero_mem,fun j ↦ by simp⟩
    | add x y _ _ u v =>
      exact ⟨S.add_mem u.1 v.1,T.add_mem u.2.1 v.2.1,fun j ↦ by simp [u.2.2,v.2.2]⟩
    | smul a x _ u =>
      exact ⟨S.smul_mem _ u.1,T.smul_mem _ u.2.1,fun j ↦ by simp [u.2.2]⟩
  have h (x : V × W) (hx : x ∈ R) (h₀ : A.prodMap B (D x) = 0) : A.prodMap B x = 0 := by
    obtain ⟨hp,hw,hh⟩ := hr x hx
    obtain ⟨h₁,h₂⟩ := hk x.1 hp x.2 hw hh (congrArg Prod.fst h₀) (congrArg Prod.snd h₀)
    exact Prod.ext h₁ h₂
  obtain ⟨x,hx,h'⟩ := solve_generators t hs h (i,0)
  rw [show t (i,0) = (f i,g i) by simp [t]] at h'
  exact ⟨x.1,(hr x hx).1,congrArg Prod.fst h'⟩

end Upq.Hermitian
