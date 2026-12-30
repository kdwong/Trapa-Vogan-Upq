import Upq.StableSpan

/-! # A criterion for containment in the radical of the opposition form -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L M : Space n}
namespace StableFamily
variable (B : A.StableFamily) (F : A.Realization)

theorem stable : Kernel.CoefficientsStable F.E (B.subspace F) := by
  refine ⟨B.lower F,fun i j v hv ↦ ?_⟩
  have he := B.entry F i j v hv
  rw [Aux.P,quad_apply] at he
  apply (B.subspace F).sub_mem_iff_right _ |>.mp he
  apply Submodule.add_mem
  · split
    · exact Submodule.smul_mem _ _ hv
    · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (B.lower F i j v hv)

theorem trivial {D : Rows} (ha : A.Presents D) : B.subspace F = ⊥ := by
  by_contra hn
  have he := F.G.upper_irreducible _ F.Y.simple (B.fixed F) hn (B.stable F)
  obtain ⟨U,hu⟩ := Space.External.simple ha.2.1
  obtain ⟨x,hx,hx₀,hk⟩ := hu.highest
  obtain ⟨T,ht⟩ := F.of_vector hu.rational hx
  have h₀ (u : U.V) : F.H.toForm (T u) (T u) = 0 := by
    have hh : B.subspace F ≤ ker (F.H.toForm (T u)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨L,hl,S,y,hs,hy,v,rfl⟩
      exact B.orthogonal F hl hu hs ht.lower hy u v
    have hv : T u ∈ B.subspace F := by rw [he]; exact fun a b ↦ ht.lower.fixed a b u
    exact hh hv
  have hz := ht.trace ht hu.rational
  rw [tracePair_apply,Finset.sum_eq_zero (fun i _ ↦ h₀ _),fixes_highest ha hu.rational hx hk,
    eq_comm,inner_self_eq_zero] at hz
  exact hx₀ hz

theorem radical {D : Rows} (ha : A.Presents D) (hl : L.Rational)
    {x : L.V} (hw : x ∈ L.weight A.γ) (hx : B.vanishes L x) : A.H L x = 0 := by
  obtain ⟨R⟩ := realize ha
  obtain ⟨S,hs⟩ := R.of_vector hl hw
  apply (hs.vanish hl).mpr
  apply LinearMap.ext
  intro u
  have hv : S u ∈ B.subspace R := Submodule.subset_span ⟨L,hl,S,x,hs,hx,u,rfl⟩
  rwa [B.trivial R ha,Submodule.mem_bot] at hv

end StableFamily
end Upq.Angular.Order
