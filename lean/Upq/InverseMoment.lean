import Upq.JointSolve

/-! # Recovering the inverse coefficient from the nonnegative powers -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem inverse_moment {P : Module.End ℂ V} {Q : Module.End ℂ W}
    {x y p : V} {u v q : W}
    (hp : Function.Injective P) (hq : Function.Injective Q)
    (he : ∀ m : ℕ, ⟪(P^m) x,y⟫_ℂ = ⟪(Q^m) u,v⟫_ℂ)
    (h₁ : P p = x) (h₂ : Q q = u) : ⟪p,y⟫_ℂ = ⟪q,v⟫_ℂ := by
  let f : ℕ → V × W := fun m ↦ ((P^m) x,(Q^m) u)
  have hs (m) : P.prodMap Q (f m) ∈ Submodule.span ℂ (Set.range f) := by
    apply Submodule.subset_span
    exact ⟨m+1,by simp only [f,pow_succ',Module.End.mul_apply,prodMap_apply]⟩
  have hk (z) (_ : z ∈ Submodule.span ℂ (Set.range f)) (hz : P.prodMap Q z = 0) : z = 0 :=
    Prod.ext (hp ((show P z.1 = 0 from congrArg Prod.fst hz).trans (map_zero P).symm)) (hq ((show Q z.2 = 0 from congrArg Prod.snd hz).trans
        (map_zero Q).symm))
  obtain ⟨z,hz,hz'⟩ := solve_generators (B := LinearMap.id) f hs hk 0
  have hz'' : P.prodMap Q z = (x,u) := by simpa [f] using hz'
  have h : ⟪z.1,y⟫_ℂ = ⟪z.2,v⟫_ℂ := by
    clear hz' hz''
    induction hz using Submodule.span_induction with
    | mem z hm => obtain ⟨i,rfl⟩ := hm; exact he i
    | zero => simp
    | add z w _ _ h₁ h₂ => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,h₁,h₂]
    | smul a z _ h => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,h]
  rw [hp ((show P z.1 = x from congrArg Prod.fst hz'').trans h₁.symm),
    hq ((show Q z.2 = u from congrArg Prod.snd hz'').trans h₂.symm)] at h
  exact h

end Upq.Hermitian
