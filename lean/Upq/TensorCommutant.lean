import Upq.TensorOrbit

/-! # Schur–Weyl duality with a prescribed self-adjoint set of operators

For a unital multiplicatively closed set D of matrices closed under
adjoints, consider its commutant as a Lie algebra. On the tensor power,
the commutant of this Lie algebra is spanned by permutations of the
factors composed with independent actions of D on the factors. -/

noncomputable section
open Matrix Finset
open scoped Matrix
namespace Upq.Invariant
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

structure Closed (D : Set (Mat α)) : Prop where
  one : (1 : Mat α) ∈ D
  mul : ∀ A ∈ D, ∀ B ∈ D, A * B ∈ D
  adj : ∀ A ∈ D, Aᴴ ∈ D

def actions (ι : Type) [Fintype ι] [DecidableEq ι] (D : Set (Mat α)) :=
  Submodule.span ℂ {M : Mat (ι → α) | ∃ (A : ι → Mat α) (σ : Equiv.Perm ι),
    (∀ i, A i ∈ D) ∧ box A * shuffle α σ = M}

variable {D : Set (Mat α)}

theorem Closed.shuffle (h : Closed D) (σ : Equiv.Perm ι) : shuffle α σ ∈ actions ι D :=
  Submodule.subset_span ⟨fun _ ↦ 1,σ,fun _ ↦ h.one,by rw [box_one,one_mul]⟩

theorem Closed.spot (h : Closed D) (i : ι) {B : Mat α} (hb : B ∈ D) :
    spot i B ∈ actions ι D := by
  refine Submodule.subset_span ⟨Function.update (fun _ ↦ 1) i B,Equiv.refl ι,?_,by rw [shuffle_refl,mul_one]; rfl⟩
  intro j
  by_cases he : j = i
  · subst j; rw [Function.update_self]; exact hb
  rw [Function.update_of_ne he]
  exact h.one

theorem Closed.product (h : Closed D) (M : Mat (ι → α)) (hm : M ∈ actions ι D)
    (N : Mat (ι → α)) (hn : N ∈ actions ι D) : M * N ∈ actions ι D := by
  induction hm using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨A,σ,ha,rfl⟩ := ha
    induction hn using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨B,τ,hb,rfl⟩ := hb
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (Upq.Invariant.shuffle α σ),shuffle_box,
        Matrix.mul_assoc (box (B ∘ σ.symm)),shuffle_comp,← Matrix.mul_assoc,box_mul]
      exact Submodule.subset_span ⟨_,_,fun i ↦ h.mul _ (ha i) _ (hb (σ.symm i)),rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih ik => rw [mul_add]; exact Submodule.add_mem _ ih ik
    | smul a _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [add_mul]; exact Submodule.add_mem _ ih ik
  | smul a _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih

theorem Closed.star (h : Closed D) (M : Mat (ι → α)) (hm : M ∈ actions ι D) :
    Mᴴ ∈ actions ι D := by
  induction hm using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨A,σ,ha,rfl⟩ := ha
    rw [conjTranspose_mul,shuffle_adj,box_adj,shuffle_box]
    exact Submodule.subset_span ⟨_,_,fun i ↦ h.adj _ (ha (σ i)),rfl⟩
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [conjTranspose_add]; exact Submodule.add_mem _ ih ik
  | smul a _ _ ih => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ ih

private def average (M : Mat (ι → α)) :=
  ∑ σ : Equiv.Perm ι, shuffle α σ * M * shuffle α σ.symm

private theorem average_box (A : ι → Mat α) : average (box A) = orbit A := by
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [shuffle_box,Matrix.mul_assoc,shuffle_comp,Equiv.symm_trans_self,shuffle_refl,mul_one]

theorem schur_weyl (h : Closed D) (C : Mat (ι → α))
    (hc : ∀ B ∈ central D, Commute C (derivation ι B)) : C ∈ actions ι D := by
  refine bicommutant _ (by simpa using h.shuffle (Equiv.refl ι)) h.product h.star C ?_
  intro T ht
  have hf : average T = Fintype.card (Equiv.Perm ι) • T := by
    unfold average
    have he (σ : Equiv.Perm ι) : shuffle α σ * T * shuffle α σ.symm = T := by
      rw [ht _ (h.shuffle _),Matrix.mul_assoc,shuffle_comp,Equiv.symm_trans_self,shuffle_refl,mul_one]
    simp only [he, sum_const,card_univ]
  have ht' := separate D T (fun i B hb ↦ ht _ (h.spot i hb))
  apply commute_nsmul (Fintype.card_ne_zero (α := Equiv.Perm ι))
  rw [← hf]
  clear ht hf
  induction ht' using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨A,ha,rfl⟩ := ha
    rw [average_box]
    exact commute_orbit D C hc A ha
  | zero => simp [average]
  | add X Y _ _ hx hy =>
    rw [show average (X + Y) = average X + average Y by
      simp only [average,mul_add,add_mul,sum_add_distrib]]
    exact hx.add_right hy
  | smul a X _ hx =>
    rw [show average (a • X) = a • average X by
      simp only [average,mul_smul_comm,smul_mul_assoc,smul_sum]]
    exact hx.smul_right a

end Upq.Invariant
