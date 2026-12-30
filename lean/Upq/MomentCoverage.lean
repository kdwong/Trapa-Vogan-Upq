import Upq.MomentExtension

/-! # Reconstruction of a vector from the two families -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : Submodule ℂ V} {T : Submodule ℂ W} {H K B C D : Module.End ℂ V}
    {J Q : Module.End ℂ W} {F : V →ₗ[ℂ] W} {m : ℝ}
namespace MomentExtension

theorem matched.neg {q : V} {r : W} (he : matched S K D Q F q r) :
    matched S K D Q F (-q) (-r) := by
  simpa only [matched,neg_one_smul] using JointSpan.smul (-1:ℂ) he

variable (h : MomentExtension S T H K B D J Q F)
include h

theorem cover {v : W} (hv : v ∈ T) :
    ∃ p ∈ S, ∃ (q : V) (r : W), matched S K D Q F q r ∧ v = F p - r := by
  let U : Submodule ℂ W := {
    carrier := {w | ∃ p ∈ S, ∃ (q : V) (r : W), matched S K D Q F q r ∧ w = F p - r}
    zero_mem' := ⟨0,S.zero_mem,0,0,JointSpan.zero,by simp⟩
    add_mem' := by
      rintro _ _ ⟨p,hp,q,r,he,rfl⟩ ⟨a,ha,b,c,hf,rfl⟩
      refine ⟨p+a,S.add_mem hp ha,_,_,JointSpan.add he hf,?_⟩
      rw [map_add]
      abel
    smul_mem' := by
      rintro c _ ⟨p,hp,q,r,he,rfl⟩
      exact ⟨c • p,S.smul_mem _ hp,_,_,JointSpan.smul c he,by rw [map_smul,smul_sub]⟩
  }
  suffices T ≤ U from this hv
  apply h.full
  · rintro _ ⟨p,hp,q,r,he,rfl⟩
    exact T.sub_mem (h.stableF _ hp) (h.mem he).2
  · exact fun p hp ↦ ⟨p,hp,0,0,JointSpan.zero,by rw [sub_zero]⟩
  · rintro _ ⟨p,hp,q,r,he,rfl⟩
    refine ⟨0,S.zero_mem,_,_,JointSpan.add (next he) (matched.neg (basic hp)),?_⟩
    rw [map_zero,map_sub]
    abel

theorem pair_ground {q : V} {r : W} (he : matched S K D Q F q r) {p : V} (hp : p ∈ S) :
    ⟪J r,F p⟫_ℂ = ⟪H (B q),K p⟫_ℂ := by
  induction he with
  | basic i => exact h.moments _ i.2.property _ hp _
  | zero => simp
  | add _ _ ih ih' => rw [map_add,map_add,map_add,inner_add_left,inner_add_left,ih,ih']
  | smul a _ ih => rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,ih]

theorem pair_powers {q q' : V} {r r' : W} (he : matched S K D Q F q r)
    (he' : matched S K D Q F q' r') :
    ⟪J r,r'⟫_ℂ = ⟪H (B (D q)),q'⟫_ℂ := by
  symm
  apply JointSpan.pairing (A := H * B * D) (B := J) _ he he'
  intro i j
  simp only [Module.End.mul_apply,← Module.End.mul_apply D (D^_),← pow_succ']
  have h₁ := h.symmI.powers h.stableI (h.stableK _ i.2.property) (h.stableK _ j.2.property)
    (i.1+1) j.1
  have h₂ := h.symmQ.powers h.stableQ (h.stableF _ i.2.property) (h.stableF _ j.2.property)
    (i.1+1) (j.1+1)
  rw [Module.End.mul_apply,Module.End.mul_apply] at h₁
  rw [h₁,h₂,show j.1+1+(i.1+1) = j.1+(i.1+1)+1 by omega,h.moments _ i.2.property _ j.2.property]

end MomentExtension
end Upq.Hermitian
