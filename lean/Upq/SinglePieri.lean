import Upq.ProductPieri
import Upq.TypeSplitting
import Upq.CompactInflation
import Upq.DualTensor

/-! # The one-factor rules from the product Pieri theorem

Take the first factor of rank zero. Complete reducibility supplies
orthogonal summands and the product theorem identifies their support.
-/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular.Space
open Upq.Compact Lowering PieriFormula
variable {n : ℕ} {L M : Space n} {δ γ : Weight n}

def HasTop (M : Space n) (γ : Weight n) : Prop :=
  ∃ v ∈ M.weight γ, v ≠ 0 ∧ ∀ i j, i < j → M.E i j v = 0

theorem Simple.uniqueTop (h : L.Simple δ) (ht : L.HasTop γ) : δ = γ := by
  obtain ⟨v,hv,hn,hk⟩ := ht
  obtain ⟨u,hu,hu₀,hk'⟩ := h.highest
  by_contra he
  have hz : ∀ z, Span L.E u z → ⟪z,v⟫_ℂ = 0 := by
    intro z hz
    induction hz with
    | gen => exact h.rational.distinct hu hv he
    | zero => exact inner_zero_left _
    | add _ _ hi hj => rw [inner_add_left,hi,hj,add_zero]
    | smul _ _ hi => rw [inner_smul_left,hi,mul_zero]
    | lie hab _ _ => rw [h.rational.hermitian,hk _ _ hab,inner_zero_right]
  exact hn (inner_self_eq_zero.mp (hz v (h.generated hu hu₀ hk' v)))

theorem Decomposition.support (D : M.Decomposition) : M.HasTop γ ↔ ∃ i, D.δ i = γ := by
  constructor
  · rintro ⟨x,hx,hn,hk⟩
    obtain ⟨v,hv,rfl⟩ := D.expand hx
    have ne : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hn (by simp [join,h])
    obtain ⟨i,hi⟩ := ne
    refine ⟨i,(D.simple i).uniqueTop ⟨v i,hv i,hi,?_⟩⟩
    intro a b hab
    have he := hk a b hab
    rw [D.action] at he
    have h₀ : D.join 0 = 0 := by simp [join]
    exact congrFun (D.join_injective (he.trans h₀.symm)) i
  · rintro ⟨i,rfl⟩
    obtain ⟨x,hx,hn,hk⟩ := (D.simple i).highest
    refine ⟨(D.emb i).f x,fun j ↦ ?_,?_,fun a b hab ↦ ?_⟩
    · rw [(D.emb i).equiv,hx,map_smul]
    · intro e
      have he := (D.emb i).isometry x x
      rw [e,inner_zero_left] at he
      exact hn (inner_self_eq_zero.mp he.symm)
    · rw [(D.emb i).equiv,hk _ _ hab,map_zero]

private theorem top_iff {W : Type} [AddCommGroup W] [Module ℂ W] {F : Action 0 n W}
    (e : M.V ≃ₗ[ℂ] W)
    (he : ∀ i j x, F (.inr i) (.inr j) (e x) = e (M.E i j x)) (hg : Antitone γ) :
    M.HasTop γ ↔ highest F (dominantLower 0 hg) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,hx,hn,hk⟩
    refine ⟨e x,?_,by simpa using hn⟩
    rintro (i|i) (j|j) hij
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    change i ≤ j at hij
    rw [he]
    rcases hij.eq_or_lt with rfl|h
    · simp [hx i,dominantLower,lowerType]
    · simp [hk _ _ h,h.ne]
  · rintro ⟨y,hy,hn⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,fun i ↦ ?_,by simpa using hn,fun i j hij ↦ ?_⟩
    · apply e.injective
      rw [← he,hy _ _ (show Precedes (.inr i : Index 0 n) (.inr i) from le_rfl)]
      simp [dominantLower,lowerType]
    · apply e.injective
      rw [← he,hy _ _ (show Precedes (.inr i : Index 0 n) (.inr j) from hij.le)]
      simp [hij.ne]

private theorem singleStep (hd : Antitone δ) (hg : Antitone γ) (d : ℤ) :
    Step d (dominantLower 0 hd) (dominantLower 0 hg) ↔
      ∃ i, γ = δ + d • box i := by
  constructor
  · rintro ⟨i|i,e⟩
    · exact i.elim0
    refine ⟨i,?_⟩
    funext j
    have h := congrArg (fun μ ↦ entry μ (.inr j)) e
    rw [singleChange_entry] at h
    by_cases a : i = j <;> simp [dominantLower,lowerType,box,a,eq_comm] at h ⊢ <;>
      first | exact_mod_cast h | exact_mod_cast h.symm
  · rintro ⟨i,rfl⟩
    refine ⟨.inr i,?_⟩
    unfold dominantLower lowerType singleChange
    dsimp only
    congr 1
    · funext j; exact j.elim0
    · funext j; by_cases a : i = j <;> simp [box,a,eq_comm]

theorem Simple.uniqueInflated (hl : L.Simple δ) :
    UniqueTop (L.inflate 0) (dominantLower 0 hl.dominant) ⊤ := by
  intro α x _ hn hx
  choose γ he using α.property.2.2.2
  have ht : L.HasTop γ := by
    refine ⟨x,fun i ↦ ?_,hn,fun i j hij ↦ ?_⟩
    · simpa [inflate,he] using hx (.inr i) (.inr i) (show i ≤ i from le_rfl)
    · simpa [inflate,hij.ne] using hx (.inr i) (.inr j) hij.le
  have h := hl.uniqueTop ht
  apply Subtype.ext
  apply entry_injective
  funext i
  cases i with
  | inl i => exact i.elim0
  | inr i => exact (he i).trans (by rw [← h]; rfl)

private theorem pieri_support (hl : L.Simple δ) (hg : Antitone γ) (b : Bool)
    (e : M.V ≃ₗ[ℂ] (Index 0 n → L.V))
    (he : ∀ i j x, tensor b (L.inflate 0) (.inr i) (.inr j) (e x) = e (M.E i j x)) :
    M.HasTop γ ↔ ∃ i, γ = δ + dir b • box i := by
  let μ := dominantLower 0 hl.dominant
  let ν := dominantLower 0 hg
  have hn : highest (L.inflate 0) μ ≠ ⊥ :=
    (top_iff (LinearEquiv.refl ℂ L.V) (fun _ _ _ ↦ rfl) hl.dominant).mp hl.highest
  have ht : copies (Index 0 n) (⊤ : Submodule ℂ L.V) = ⊤ := top_unique fun _ _ _ ↦ Submodule.mem_top
  have H := pieriAt b (inflate_rational hl.rational 0) μ ν ⊤
    (fun _ _ _ _ _ ↦ Submodule.mem_top) hl.uniqueInflated
  simp only [weightSpace,ht,inf_top_eq] at H
  rw [top_iff e he hg,← singleStep hl.dominant hg (dir b)]
  refine ⟨fun h ↦ Classical.byContradiction fun hs ↦ h (H.2 hs),fun h ↦ ?_⟩
  obtain ⟨f⟩ := H.1 h
  obtain ⟨x,hx,hx₀⟩ := (Submodule.ne_bot_iff _).mp hn
  refine (Submodule.ne_bot_iff _).mpr ⟨_,(f ⟨x,⟨hx,Submodule.mem_top⟩⟩).property.1,fun heq ↦ hx₀ ?_⟩
  exact congrArg Subtype.val (f.injective ((Subtype.ext heq).trans (map_zero f).symm))

def bundleEquiv (L : Space n) : L.Bundle ≃ₗ[ℂ] (Index 0 n → L.V) where
  toFun x i := L.component (i.elim Fin.elim0 id) x
  invFun y := WithLp.toLp 2 (fun i ↦ y (.inr i))
  left_inv _ := rfl
  right_inv y := by funext i; cases i with | inl i => exact i.elim0 | inr i => rfl
  map_add' x y := by funext i; exact map_add _ _ _
  map_smul' c x := by funext i; exact map_smul _ _ _

theorem External.pieri {L : Space n} {δ : Weight n} (hl : L.Simple δ) :
    (∃ D : L.defining.Decomposition, D.Types (AddBox δ)) ∧
    ∃ D : L.contragredient.Decomposition, D.Types (Subtract δ) := by
  obtain ⟨D⟩ := External.complete hl.rational.defining
  obtain ⟨B⟩ := External.complete hl.rational.contragredient
  have pos {γ : Weight n} (hg : Antitone γ) :
      (∃ i, D.δ i = γ) ↔ ∃ i, γ = δ + box i := by
    rw [← D.support,pieri_support (M := L.defining) hl hg false L.bundleEquiv ?_]
    · simp [dir]
    intro i j x
    funext k
    cases k with
    | inl k => exact k.elim0
    | inr k =>
      simp only [tensor,Bool.false_eq_true,↓reduceIte,TensorPair.defining_apply, Sum.inr.injEq, eq_comm (a := k)]
      exact (L.defining_apply i j k x).symm
  have neg {γ : Weight n} (hg : Antitone γ) :
      (∃ i, B.δ i = γ) ↔ ∃ i, γ = δ - box i := by
    rw [← B.support,pieri_support (M := L.contragredient) hl hg true L.bundleEquiv ?_]
    · simp [dir,sub_eq_add_neg]
    intro i j x
    funext k
    cases k with
    | inl k => exact k.elim0
    | inr k =>
      simp only [tensor,↓reduceIte,TensorPair.dual_apply, Sum.inr.injEq, eq_comm (a := k)]
      exact (L.contragredient_apply i j k x).symm
  exact ⟨⟨D,fun i ↦ ⟨(D.simple i).dominant,(pos (D.simple i).dominant).mp ⟨i,rfl⟩⟩,
    fun _ h ↦ (pos h.1).mpr h.2⟩,
    ⟨B,fun i ↦ ⟨(B.simple i).dominant,(neg (B.simple i).dominant).mp ⟨i,rfl⟩⟩,
    fun _ h ↦ (neg h.1).mpr h.2⟩⟩

end Upq.Angular.Space
