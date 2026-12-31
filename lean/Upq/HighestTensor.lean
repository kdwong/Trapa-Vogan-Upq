import Upq.CompactExtremes

/-! # Contraction of highest tensors and the Cartan summand -/

noncomputable section
namespace Upq.Compact
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Action p q V}

variable {μ : Dominant p q}

namespace Split
open Submodule Finset
variable {x : V}

open scoped TensorProduct
variable {W : Type} [AddCommGroup W] [Module ℂ W] {F : Action p q W}
  {D : Action p q (V ⊗[ℂ] W)} {z : V ⊗[ℂ] W} {γ : Dominant p q}

def TensorRule (E : Action p q V) (F : Action p q W) (D : Action p q (V ⊗[ℂ] W)) :=
  ∀ i j v w, D i j (v ⊗ₜ[ℂ] w) = E i j v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] F i j w

def left (z : V ⊗[ℂ] W) : Module.Dual ℂ W →ₗ[ℂ] V :=
  (LinearMap.tensorComponent (M := V) (N := W) (R := ℂ)).flip z

def right (z : V ⊗[ℂ] W) (f : Module.Dual ℂ V) : W :=
  left (TensorProduct.comm ℂ V W z) f

lemma left_ne [FiniteDimensional ℂ W] (hz : z ≠ 0) : LinearMap.range (left z) ≠ ⊥ := by
  let b := Module.finBasis ℂ W
  have h (u : V ⊗[ℂ] W) : ∑ i, left u (b.coord i) ⊗ₜ[ℂ] b i = u := by
    induction u using TensorProduct.induction_on with
    | zero => simp [left]
    | tmul v w =>
      simp only [left,LinearMap.flip_apply,LinearMap.tensorComponent_tmul,TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum]
      exact congrArg (fun w ↦ v ⊗ₜ[ℂ] w) (b.sum_repr w)
    | add u v hu hv =>
      simp only [left,LinearMap.flip_apply,map_add,LinearMap.add_apply,TensorProduct.add_tmul,sum_add_distrib] at *
      rw [hu,hv]
  intro he
  have hf := LinearMap.range_eq_bot.mp he
  exact hz (by simpa [hf] using (h z).symm)

lemma left_rule (hd : TensorRule E F D) (i j : Index p q) (g : Module.Dual ℂ W) :
    left (D i j z) g = E i j (left z g) + left z (g.comp (F i j)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [left]
  | tmul v w => simp [hd i j v w,left,LinearMap.tensorComponent_tmul]
  | add u v hu hv =>
    simp only [left,LinearMap.flip_apply,map_add,LinearMap.add_apply] at *
    rw [hu,hv]; abel

lemma flip_rule (hd : TensorRule E F D) :
    TensorRule F E (fun i j ↦ (TensorProduct.comm ℂ V W).toLinearMap.comp
      ((D i j).comp (TensorProduct.comm ℂ W V).toLinearMap)) := by
  intro i j w v
  simp [hd i j v w,add_comm]

lemma high_flip (hz : z ∈ highest D γ) :
    TensorProduct.comm ℂ V W z ∈ highest (fun i j ↦ (TensorProduct.comm ℂ V W).toLinearMap.comp
      ((D i j).comp (TensorProduct.comm ℂ W V).toLinearMap)) γ := by
  intro i j e
  have he : TensorProduct.comm ℂ W V (TensorProduct.comm ℂ V W z) = z := by simp
  change TensorProduct.comm ℂ V W (D i j (TensorProduct.comm ℂ W V (TensorProduct.comm ℂ V W z))) = _
  rw [he,hz i j e,map_smul]

lemma right_nonzero [FiniteDimensional ℂ W] (hd : TensorRule E F D)
    (hr : Rational E) (hc : Cyclic E x) (ht : x ∈ highest E μ)
    {f : Module.Dual ℂ V} (hf : f x = 1)
    (hz : z ∈ highest D γ) (hn : z ≠ 0) : right z f ≠ 0 := by
  have hs : UpperStable E (LinearMap.range (left z)) := by
    rintro i j e _ ⟨g,rfl⟩
    have h := left_rule (z := z) hd i j g
    rw [hz i j e] at h
    rw [eq_sub_iff_add_eq.mpr h.symm]
    refine sub_mem ?_ ⟨_,rfl⟩
    have hsm (a : ℂ) : left (a • z) g = a • left z g := by simp only [left,map_smul,LinearMap.smul_apply]
    rw [hsm]
    exact smul_mem _ _ (LinearMap.mem_range_self _ _)
  obtain ⟨ν,y,⟨g,rfl⟩,hy,hny⟩ := upper_exists hr hs (left_ne hn)
  have hi := hc _ (isotype_stable _ μ) (highest_le _ _ ht)
  obtain rfl := unique_top (μ := μ) hr (by rw [hi]; trivial) hy hny
  obtain ⟨a,ha⟩ := line hr hc ht (top_wt hy)
  have pair (u : V ⊗[ℂ] W) : f (left u g) = g (right u f) := by
    induction u using TensorProduct.induction_on with
    | zero => simp [left,right]
    | tmul v w => simp [left,right,mul_comm]
    | add u v hu hv =>
      simp only [right,left,map_add,LinearMap.add_apply] at *
      rw [hu,hv]
  intro e
  have he := pair z
  rw [← ha,map_smul,hf,e,map_zero,smul_eq_mul,mul_one] at he
  exact hny (by rw [← ha,he,zero_smul])

lemma right_weight (hd : TensorRule E F D) (hz : z ∈ highest D γ)
    {f : Module.Dual ℂ V} (hf : ∀ i y, f (E i i y) = (entry μ.val i : ℂ) * f y) :
    wt F (entry γ.val - entry μ.val) (right z f) := by
  intro i
  have h := left_rule (z := TensorProduct.comm ℂ V W z) (flip_rule hd) i i f
  have e : f.comp (E i i) = (entry μ.val i : ℂ) • f := LinearMap.ext (hf i)
  rw [top_wt (high_flip hz) i,e,map_smul] at h
  have sm (a : ℂ) (u : W ⊗[ℂ] V) : left (a • u) f = a • left u f := by
    simp only [left,map_smul,LinearMap.smul_apply]
  rw [sm] at h
  rw [Pi.sub_apply,Complex.ofReal_sub,sub_smul]
  exact (eq_sub_iff_add_eq.mpr h.symm)

lemma cartan [FiniteDimensional ℂ W] (hd : TensorRule E F D)
    (hr : Rational E) (hc : Cyclic E x) (ht : x ∈ highest E μ) (hn : x ≠ 0)
    {y : W} {ν : Dominant p q} (hs : Rational F) (hg : Cyclic F y)
    (hy : y ∈ highest F ν) (hny : y ≠ 0)
    (he : ∀ i, entry γ.val i = entry μ.val i + entry ν.val i) :
    Module.finrank ℂ (highest D γ) = 1 := by
  obtain ⟨f,hf,hff⟩ := coefficient hr ht hn
  have hu : x ⊗ₜ[ℂ] y ∈ highest D γ := by
    intro i j e
    rw [hd,ht _ _ e,hy _ _ e]
    split
    · rw [he,Complex.ofReal_add,add_smul,TensorProduct.smul_tmul',TensorProduct.tmul_smul]
    · simp
  have hv : right (x ⊗ₜ[ℂ] y) f = y := by simp [right,left,hf]
  have hne : x ⊗ₜ[ℂ] y ≠ 0 := by
    intro e; rw [e] at hv; exact hny (by simpa [right,left] using hv.symm)
  suffices highest D γ = ℂ ∙ (x ⊗ₜ[ℂ] y) by rw [this,finrank_span_singleton hne]
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr hu)
  intro w hw
  have hi := right_weight hd hw hff
  rw [show entry γ.val - entry μ.val = entry ν.val from funext fun i ↦ by
    rw [Pi.sub_apply,he,add_sub_cancel_left]] at hi
  obtain ⟨a,ha⟩ := line hs hg hy hi
  apply mem_span_singleton.mpr
  refine ⟨a,sub_eq_zero.mp ?_⟩
  by_contra heq
  apply right_nonzero hd hr hc ht hf ((highest D γ).sub_mem
    ((highest D γ).smul_mem a hu) hw) heq
  have H : right (a • (x ⊗ₜ[ℂ] y) - w) f = a • right (x ⊗ₜ[ℂ] y) f - right w f := by
    simp only [left,right,map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply]
  rw [H,hv,ha,sub_self]

lemma both [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hd : TensorRule E F D)
    (hr : Rational E) (hc : Cyclic E x) (ht : x ∈ highest E μ) (hn : x ≠ 0)
    {y : W} {ν : Dominant p q} (hs : Rational F) (hg : Cyclic F y)
    (hy : y ∈ highest F ν) (hny : y ≠ 0) (hz : z ∈ highest D γ) (hnz : z ≠ 0)
    (i : Index p q) (a b : ℝ) :
    ((∀ j, sign i = sign j → entry ν.val j ≤ a) → entry γ.val i ≤ entry μ.val i + a) ∧
    ((∀ j, sign i = sign j → b ≤ entry μ.val j) → b + entry ν.val i ≤ entry γ.val i) := by
  obtain ⟨f,hf,hff⟩ := coefficient hr ht hn
  obtain ⟨g,hg',hgg⟩ := coefficient hs hy hny
  have h₁ := bounds hs (hg _ (isotype_stable _ ν) (highest_le _ _ hy))
    (right_weight hd hz hff) (right_nonzero hd hr hc ht hf hz hnz) i
  have h₂ := bounds hr (hc _ (isotype_stable _ μ) (highest_le _ _ ht))
    (right_weight (flip_rule hd) (high_flip hz) hgg)
    (right_nonzero (flip_rule hd) hs hg hy hg' (high_flip hz)
      ((map_ne_zero_iff _ (TensorProduct.comm ℂ V W).injective).mpr hnz)) i
  constructor
  · intro h; have := h₁.1 a h; rw [Pi.sub_apply] at this; linarith
  · intro h; have := h₂.2 b h; rw [Pi.sub_apply] at this; linarith

lemma finite_tops [FiniteDimensional ℂ V] (E : Action p q V) :
    {μ | 0 < Module.finrank ℂ (highest E μ)}.Finite := by
  have ht (j) : {t : ℝ | (E j j).HasEigenvalue (t : ℂ)}.Finite :=
    (E j j).finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn
  refine ((Set.Finite.pi' ht).preimage (f := fun μ : Dominant p q ↦ entry μ.val)
    (entry_injective.comp Subtype.val_injective).injOn).subset ?_
  intro μ hm i
  have := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ (highest E μ) from hm)
  obtain ⟨x,hx⟩ := exists_ne (0 : highest E μ)
  exact Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mpr (top_wt x.property i),fun e ↦ hx (Subtype.ext e)⟩)

end Split
end Upq.Compact
