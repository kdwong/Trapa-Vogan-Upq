import Upq.CrossWords
import Upq.LoweringWeights

/-! # The first lowering between the two intervals

The left total increases by one at every lowering. Orthogonality of distinct
weights therefore leaves precisely the direct column in the required weight. -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace TensorProduct
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c t : ℤ} {A : Order n} {x : Row} {α : Weight a} {β : Weight b} {w : M.V}

theorem Word.diagonal {F : JointFace S L N M c} (h : F.Word t α β w) (hm : M.Rational) :
    (∀ i, M.E (S.l i) (S.l i) w = ((-α i : ℤ) : ℂ) • w) ∧
    (∀ k, M.E (S.r k) (S.r k) w = (β k : ℂ) • w) := by
  induction h with
  | top hu hv _ =>
    constructor
    · intro i
      rw [F.left,hu,map_smul,LinearMap.smul_apply,Int.cast_neg,neg_smul]
    · intro k
      rw [F.right,hv,map_smul]
  | step h i k ih =>
    constructor
    · intro j
      rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.lr j k).ne,
        ih.1,map_smul,Pi.add_apply,box]
      simp only [S.l_anti.injective.eq_iff]
      split <;> subst_vars <;> simp [add_smul]
    · intro l
      rw [sub_eq_iff_eq_add.mp (hm.bracket _ _ _ _ _),if_neg (S.lr i l).ne',
        ih.2,map_smul,Pi.add_apply,box]
      simp only [S.r_mono.injective.eq_iff]
      split <;> subst_vars <;> simp [add_smul]
      abel

theorem Word.weights {F : JointFace S L N M c} (h : F.Word t α β w) (hm : M.Rational)
    (hw : w ∉ ((M.omitAt S.mark).weight A.γ)ᗮ) : α = (S.L A).γ ∧ β = (S.R A).γ := by
  rw [Submodule.mem_orthogonal] at hw
  push Not at hw
  obtain ⟨v,hv,hp⟩ := hw
  have match_weight (j : Fin n) (d : ℤ)
      (he : (M.omitAt S.mark).E j j w = (d:ℂ) • w) : d = A.γ j := by
    have eq := (hm.omitAt S.mark).hermitian j j v w
    rw [hv,he,inner_smul_left,inner_smul_right,map_intCast] at eq
    exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ hp eq.symm)
  obtain ⟨hl,hr⟩ := h.diagonal hm
  constructor
  · funext i
    rw [Sides.Lγ,← match_weight _ _ (hl i),neg_neg]
  · funext k
    exact match_weight _ _ (hr k)

variable (F : JointFace S L N M x.γ)

/-- A word of the required weight has precisely one lowering. -/
theorem single_preimage (hm : M.Rational) (h : F.Word t α β w)
    (ht : ∑ i, (S.L A).γ i = t + 1) (ha : α = (S.L A).γ) (hb : β = (S.R A).γ) :
    ∃ z : S.Z A L N, F.Φ A (direct z) = w := by
  rw [← ha] at ht
  cases h with
  | top _ _ he => omega
  | @step α β w h i k =>
    simp only [Pi.add_apply,sum_add_distrib,box_sum] at ht
    cases h with
    | @top α β u v hu hv _ =>
      have hu' : u ∈ L.weight ((S.L A).γ - box i) := by rwa [← ha,add_sub_cancel_right]
      have hv' : v ∈ N.weight ((S.R A).γ - box k) := by rwa [← hb,add_sub_cancel_right]
      let p : (S.L A).coeff L := ⟨_,Order.insert_mem (L := L) hu'⟩
      let q : (S.R A).coeff N := ⟨_,Order.insert_mem (L := N) hv'⟩
      exact ⟨p ⊗ₜ[ℂ] q,(F.Φ_direct p q).trans (F.direct_single hm i k u v)⟩
    | step h j l =>
      have he := h.bound
      simp only [Pi.add_apply,sum_add_distrib,box_sum] at ht
      omega

/-- Every vector of the original weight in the span of the lowering words
belongs to the image of the direct column. -/
theorem direct_preimage (hm : M.Rational) (ht : ∑ i, (S.L A).γ i = t + 1)
    (hw : w ∈ (M.omitAt S.mark).weight A.γ) (hs : w ∈ F.words t) :
    ∃ z : S.Z A L N, F.Φ A (direct z) = w := by
  let W := (M.omitAt S.mark).weight A.γ
  let T := LinearMap.range (F.Φ A ∘ₗ direct)
  have hle : F.words t ≤ T ⊔ Wᗮ := by
    apply Submodule.span_le.mpr
    rintro u ⟨α,β,h⟩
    by_cases hu : u ∈ Wᗮ
    · exact Submodule.mem_sup_right hu
    obtain ⟨ha,hb⟩ := h.weights hm hu
    exact Submodule.mem_sup_left (F.single_preimage hm h ht ha hb)
  obtain ⟨_,⟨z,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp (hle hs)
  have h : v ∈ W := by simpa using W.sub_mem hw (F.old_weight hm (direct z))
  have he := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hv v h)
  exact ⟨z,by rw [he,add_zero]; rfl⟩

end Upq.Angular.JointFace
