import Upq.CompactReciprocity
import Upq.CompactExistence

/-! # Testing compact occurrence by an outer tensor product -/

noncomputable section
open ClassicalFPP
open scoped TensorProduct
namespace Upq.Compact
open Angular
variable {p q : ℕ} {A : Space p} {B : Space q} {a : Weight p} {b : Weight q}

def outer (A : Space p) (B : Space q) : Action p q (A.V ⊗[ℂ] B.V)
  | .inl i, .inl j => (A.E i j).rTensor B.V
  | .inr i, .inr j => (B.E i j).lTensor A.V
  | _, _ => 0

theorem outer_rational (ha : A.Rational) (hb : B.Rational) : Rational (outer A B) := by
  refine ⟨?_,fun x ↦ ⟨⊤,Submodule.mem_top,fun _ _ _ _ _ ↦ Submodule.mem_top,
    inferInstance⟩,?_⟩
  · intro i j k l hij hkl z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add,add_sub_add_comm,hx,hy]
      split_ifs <;> abel
    | tmul x y =>
      rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;> rcases l with l|l
      all_goals try norm_num [sign] at hij
      all_goals try norm_num [sign] at hkl
      all_goals simp [outer,← TensorProduct.sub_tmul,← TensorProduct.tmul_sub,
        ha.bracket,hb.bracket] <;> split_ifs <;> simp [TensorProduct.tmul_sub,TensorProduct.sub_tmul,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | tmul x y =>
      induction ha.integral x using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ih ik => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ih ik
      | smul _ _ _ ih => rw [TensorProduct.smul_tmul,TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ ih
      | mem x hx =>
        obtain ⟨a,ha⟩ := hx
        induction hb.integral y using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ ih ik => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ih ik
        | smul _ _ _ ih => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ ih
        | mem y hy =>
          obtain ⟨b,hb⟩ := hy
          apply Submodule.subset_span
          refine ⟨Sum.elim a b,?_⟩
          rintro (i|i)
          · simp [outer,ha i,TensorProduct.smul_tmul]
          · simp [outer,hb i]

def rowPair (ha : Antitone a) (hb : Antitone b) : Dominant p q :=
  ⟨⟨fun i ↦ (a i:ℝ),fun j ↦ (b j:ℝ)⟩,fun _ _ h ↦ Int.cast_le.mpr (ha h),
    fun _ _ h ↦ Int.cast_le.mpr (hb h),fun i ↦ ⟨a i,rfl⟩,fun j ↦ ⟨b j,rfl⟩⟩

theorem outer_occurs {G : UnitaryPair p q} {T : Representations.{0} G.pair}
    (ht : T.IsHarishChandra) (ha : A.Simple a) (hb : B.Simple b)
    (h : G.Occurs T (rowPair ha.dominant hb.dominant)) :
    ∃ S : (A.V ⊗[ℂ] B.V) →ₗ[ℂ] T.V, Intertwines (outer A B) (G.units T) S ∧ S ≠ 0 := by
  obtain ⟨x,hx,hne,hh⟩ := ha.highest
  obtain ⟨y,hy,hny,hk⟩ := hb.highest
  have hv : x ⊗ₜ[ℂ] y ∈ highest (outer A B) (rowPair ha.dominant hb.dominant) := by
    rintro (i|i) (j|j) hij
    · change i ≤ j at hij
      rcases hij.eq_or_lt with rfl|e
      · simp [outer,hx i,rowPair,TensorProduct.smul_tmul]
      · simp [outer,hh i j e,e.ne]
    · exact False.elim hij
    · exact False.elim hij
    · change i ≤ j at hij
      rcases hij.eq_or_lt with rfl|e
      · simp [outer,hy i,rowPair]
      · simp [outer,hk i j e,e.ne]
  obtain ⟨v,hv',hnv⟩ := (G.occurs_iff_highest T ht _).mp h
  have hn : x ⊗ₜ[ℂ] y ≠ 0 := by
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hne
    intro hz
    apply hny
    simpa [hφ] using congrArg (fun v ↦ TensorProduct.lid ℂ B.V (φ.rTensor B.V v)) hz
  obtain ⟨S,hS,he⟩ := interpolate (outer_rational ha.rational hb.rational)
    (External.hcDifferential G T ht).1 hv hn hv'
  exact ⟨S,hS,fun h0 ↦ hnv (by rw [← he,h0]; rfl)⟩

theorem detect (ha : A.Rational) {f : A.V →ₗ[ℂ] ℂ} {x : A.V} (hx : f x ≠ 0) :
    ∃ a v, v ∈ A.weight a ∧ f v ≠ 0 := by
  by_contra! hn
  apply hx
  have le : Submodule.span ℂ {v | ∃ a, v ∈ A.weight a} ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro v ⟨a,h⟩
    exact hn a v h
  exact le (ha.integral x)

theorem detect_tensor (ha : A.Rational) (hb : B.Rational)
    {f : (A.V ⊗[ℂ] B.V) →ₗ[ℂ] ℂ} (hn : f ≠ 0) :
    ∃ a x b y, x ∈ A.weight a ∧ y ∈ B.weight b ∧ f (x ⊗ₜ[ℂ] y) ≠ 0 := by
  have h : ∃ x y, f (x ⊗ₜ[ℂ] y) ≠ 0 := by
    by_contra! hh
    exact hn (TensorProduct.ext' hh)
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨a,u,ha,hu⟩ := detect ha (f := f.comp ((TensorProduct.mk ℂ A.V B.V).flip y)) (x := x) hxy
  obtain ⟨b,w,hb,hw⟩ := detect hb (f := f.comp (TensorProduct.mk ℂ A.V B.V u)) (x := y) hu
  exact ⟨a,u,b,w,ha,hb,hw⟩

end Upq.Compact
end
