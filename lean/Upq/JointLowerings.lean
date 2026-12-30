import Upq.MarkedRoots

/-! # Lowering in either of the two intervals -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.JointFace
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c)

def oneL : L.Bundle →ₗ[ℂ] N.V →ₗ[ℂ] M.V :=
  (L.contraction (S.leftBlock M).down ∘ₗ F.f.flip).flip

def oneR : L.V →ₗ[ℂ] N.Bundle →ₗ[ℂ] M.V :=
  N.contraction (S.rightBlock M).down ∘ₗ F.f

def twoL : L.Bundle →ₗ[ℂ] N.Bundle →ₗ[ℂ] M.V :=
  (L.contraction (S.leftBlock M).down ∘ₗ F.oneR.flip).flip

def twoR : L.Bundle →ₗ[ℂ] N.Bundle →ₗ[ℂ] M.V :=
  N.contraction (S.rightBlock M).down ∘ₗ F.oneL

theorem oneL_apply (p : L.Bundle) (v : N.V) :
    F.oneL p v = ∑ i, M.E S.mark (S.l i) (F.f (L.component i p) v) :=
  L.contraction_sum (S.leftBlock M).down (F.f.flip v) p
theorem oneR_apply (u : L.V) (q : N.Bundle) :
    F.oneR u q = ∑ k, M.E (S.r k) S.mark (F.f u (N.component k q)) :=
  N.contraction_sum (S.rightBlock M).down (F.f u) q

theorem twoL_apply (p : L.Bundle) (q : N.Bundle) :
    F.twoL p q = ∑ i, M.E S.mark (S.l i) (F.oneR (L.component i p) q) :=
  L.contraction_sum (S.leftBlock M).down (F.oneR.flip q) p
theorem twoR_apply (p : L.Bundle) (q : N.Bundle) :
    F.twoR p q = ∑ k, M.E (S.r k) S.mark (F.oneL p (N.component k q)) :=
  N.contraction_sum (S.rightBlock M).down (F.oneL p) q

theorem twoL_single (i) (u : L.V) (q : N.Bundle) :
    F.twoL (L.insertAt i u) q = M.E S.mark (S.l i) (F.oneR u q) :=
  L.contraction_single (S.leftBlock M).down (F.oneR.flip q) i u
theorem twoR_single (k) (p : L.Bundle) (v : N.V) :
    F.twoR p (N.insertAt k v) = M.E (S.r k) S.mark (F.oneL p v) :=
  N.contraction_single (S.rightBlock M).down (F.oneL p) k v

theorem initial_left (v : N.V) : (F.f.flip v) ∈ L.intertwiners (S.leftBlock M).T := by
  rintro ⟨i,j⟩ u
  exact (neg_eq_iff_eq_neg.mpr (F.left j i u v)).symm

theorem initial_right (u : L.V) : (F.f u) ∈ N.intertwiners (S.rightBlock M).T :=
  fun kl v ↦ (F.right kl.1 kl.2 u v).symm

theorem level_left (v : N.V) (u : L.V) :
    (S.leftBlock M).H (F.f.flip v u) = ((-c:ℤ):ℂ) • F.f.flip v u := by
  rw [flip_apply,Int.cast_neg,neg_smul,← (F.mem u v).1]
  rfl

theorem level_right (u : L.V) (v : N.V) :
    (S.rightBlock M).H (F.f u v) = (c:ℂ) • F.f u v := (F.mem u v).1

theorem up_left (i) (u : L.V) (v : N.V) : (S.leftBlock M).up i (F.f u v) = 0 :=
  (F.mem u v).2.1 i
theorem up_right (k) (u : L.V) (v : N.V) : (S.rightBlock M).up k (F.f u v) = 0 :=
  (F.mem u v).2.2 k

end Upq.Angular.JointFace
