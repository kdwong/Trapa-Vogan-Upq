import Upq.Aq.WeylCharacter
import Upq.Aq.ParabolicWeights

/-! # The diagonal character of a compact type in arbitrary coordinates -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
open Angular
variable {α : Type} {h : ℕ} {V : Space h} {S : Finset (Weight h)}
  {W : Type} [AddCommGroup W] [Module ℂ W]

def weightSum (V : Space h) (S : Finset (Weight h)) (f : Weight h → α → ℤ) : RingOf α :=
  ∑ a ∈ S, AddMonoidAlgebra.single (f a) (Module.finrank ℂ (V.weight a) : ℤ)

theorem support_finite (V : Space h) :
    ∃ S : Finset (Weight h), ∀ a, CompactCharacter.degree V a ≠ 0 → a ∈ S := by
  let T := fun i ↦ {a : ℤ | (V.E i i).HasEigenvalue (a:ℂ)}
  have ht (i) : (T i).Finite :=
    (V.E i i).finite_hasEigenvalue.preimage (Int.cast_injective (α := ℂ)).injOn
  refine ⟨(Set.Finite.pi' ht).toFinset,fun a ha ↦ (Set.Finite.mem_toFinset _).mpr fun i ↦ ?_⟩
  have hp : 0 < Module.finrank ℂ (V.weight a) :=
    Nat.pos_of_ne_zero fun h ↦ ha (by rw [CompactCharacter.degree,h,Nat.cast_zero])
  have := Module.finrank_pos_iff.mp hp
  obtain ⟨v,hv⟩ := exists_ne (0 : V.weight a)
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (v.property i),
      fun he ↦ hv (Subtype.ext he)⟩)

private theorem trace_projection (V : Space h) (a : Weight h) :
    LinearMap.trace ℂ V.V (V.weight a).starProjection.toLinearMap =
      (Module.finrank ℂ (V.weight a) : ℂ) := by
  let S := V.weight a
  have e : S.orthogonalProjectionOnto.toLinearMap.comp S.subtype = LinearMap.id := by
    ext x
    exact congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self x)
  change LinearMap.trace ℂ _ (S.subtype.comp S.orthogonalProjectionOnto.toLinearMap) = _
  rw [LinearMap.trace_comp_comm',e,LinearMap.trace_id]

theorem compact_weights (hr : V.Rational) (hs : ∀ a, CompactCharacter.degree V a ≠ 0 → a ∈ S)
    (f : Weight h → α → ℤ) (A : α → Module.End ℂ W) (e : W ≃ₗ[ℂ] V.V)
    (hv : ∀ a v, e v ∈ V.weight a → ∀ i, A i v = (f a i : ℂ) • v) :
    IsCharacter A (weightSum V S f) := by
  intro l
  have eq : e.conj (operators A l) = ∑ a ∈ S,
      evaluate l (f a) • (V.weight a).starProjection.toLinearMap := by
    ext v
    apply LinearMap.eqOn_span _ (hr.integral v)
    rintro w ⟨a,ha⟩
    by_cases hn : w = 0
    · rw [hn,map_zero,map_zero]
    have ht : a ∈ S := hs a (by
      have h : 0 < Module.finrank ℂ (V.weight a) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨w,ha⟩,0,fun he ↦ hn (congrArg Subtype.val he)⟩⟩
      exact Nat.cast_ne_zero.mpr h.ne')
    rw [LinearMap.sum_apply,sum_eq_single_of_mem a ht]
    · rw [LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff.mpr ha]
      have he : e (e.symm w) ∈ V.weight a := by rwa [e.apply_symm_apply]
      have h (t : Tests α) : operators A t (e.symm w) = evaluate t (f a) • e.symm w := by
        induction t with
        | nil => simp [operators,evaluate]
        | cons t l ih =>
          change (A t.1 + t.2 • LinearMap.id : Module.End ℂ W) (operators A l (e.symm w)) =
            (((f a t.1:ℂ) + t.2) * evaluate l (f a)) • e.symm w
          rw [ih,map_smul,LinearMap.add_apply,hv _ _ he,LinearMap.smul_apply,LinearMap.id_apply,
            ← add_smul,smul_smul,mul_comm (evaluate _ _)]
      change e (operators A l (e.symm w)) = _
      rw [h,map_smul,e.apply_symm_apply]
    intro b _ hne
    have hz : (V.weight b).starProjection w = 0 :=
      (V.weight b).starProjection_apply_eq_zero_iff.mpr
        ((Submodule.mem_orthogonal _ _).mpr fun _ hb ↦ hr.distinct hb ha hne)
    rw [LinearMap.smul_apply,ContinuousLinearMap.coe_coe,hz,smul_zero]
  rw [← LinearMap.trace_conj' _ e,eq,weightSum,map_sum,map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [moment_single,map_smul,trace_projection,smul_eq_mul,mul_comm,Int.cast_natCast]

end Upq.Aq.Pf.WeylTensor
end
