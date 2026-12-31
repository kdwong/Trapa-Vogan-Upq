import Upq.CompactInterpolation
import Upq.Connected
import AlgebraicFPP.UnitaryCompactUnits
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.RationalConnectedIntertwiners

/-! # Differentiating compact comodules in the two rows

The chosen tangent generators are used only within the diagonal blocks.
Linear reductivity and the standard compact labels give integral diagonal
weights in every rational comodule. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace Upq
open Upq.Compact
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}


namespace UnitaryPair
variable (G : UnitaryPair p n)
/-- The two families of compact matrix units are tangent to the compact group. -/
theorem compact_unit (G : UnitaryPair p q) (i j : Index p q) (h : sign i = sign j) :
    ∃ D, G.coords.lie (G.pair.inclusion D) = unitMatrix i j := by
  apply (G.coords.compactMatrixMap_range _).mpr
  apply UnitarySection.single_compact
  cases i <;> cases j <;> simp [sign,UnitarySection.row] at h ⊢ <;> norm_num at h

theorem units_tangent (G : UnitaryPair p q) (T : Representations.{0} G.pair)
    {i j : Index p q} {D} (h : G.coords.lie (G.pair.inclusion D) = unitMatrix i j) :
    G.units T i j = T.action (G.pair.inclusion D) :=
  congrArg T.action (G.coords.lie.symm_apply_eq.mpr h.symm)

theorem tangent_induction (P : G.g → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hc : ∀ (c : ℂ) x, P x → P (c • x))
    (hu : ∀ i j : Index p n, sign i = sign j →
      P (G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] G.A₀)) : P (G.pair.inclusion D) := by
  let A := G.coords.lie (G.pair.inclusion D)
  have he : G.pair.inclusion D = ∑ i, ∑ j,
      A i j • G.coords.generatorUnit i j := by
    apply G.coords.lie.injective
    change A = G.coords.lie (∑ i, ∑ j, A i j • G.coords.generatorUnit i j)
    simp only [map_sum,map_smul,G.coords.lie_generatorUnit,Matrix.smul_single,
      smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single A
  have hh := (G.coords.compactMatrixMap_range A).mp ⟨D,rfl⟩
  have sum (f : Fin (p+n) → G.g) (s : Finset (Fin (p+n))) (h : ∀ i, P (f i)) :
      P (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i t e ih => rw [Finset.sum_insert e]; exact ha _ _ (h i) ih
  rw [he]
  apply sum
  intro i; apply sum; intro j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Index p n ≃ _).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Index p n ≃ _).surjective j
  by_cases e : sign i = sign j
  · exact hc _ _ (hu i j e)
  rw [hh _ _ (by cases i <;> cases j <;> simp [sign,UnitarySection.row] at *),zero_smul]
  exact hz

open Langlands.RealCoveringGroups

local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (𝒜)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def root (i j : Index p n) : 𝔨 :=
  if e : sign i = sign j then (G.compact_unit i j e).choose else 0

lemma matrix {i j : Index p n} (e : sign i = sign j) :
    G.coords.lie (G.pair.inclusion (G.root i j)) = unitMatrix i j := by
  rw [root,dif_pos e]
  exact (G.compact_unit i j e).choose_spec

lemma span_root (P : 𝔨 → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hc : ∀ (c : ℂ) x, P x → P (c • x))
    (hu : ∀ i j : Index p n, sign i = sign j → P (G.root i j)) (D : 𝔨) : P D := by
  obtain ⟨d,hd,h⟩ := G.tangent_induction (fun z ↦ ∃ d, G.pair.inclusion d = z ∧ P d)
    ⟨0,map_zero _,hz⟩ (by
      rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩; exact ⟨_,map_add _ _ _,ha _ _ hx hy⟩)
    (by rintro c _ ⟨x,rfl,hx⟩; exact ⟨_,map_smul _ _ _,hc c _ hx⟩)
    (fun i j e ↦ ⟨G.root i j,G.coords.lie.injective ((G.matrix e).trans
      (G.coords.lie_generatorUnit _ _).symm),hu i j e⟩) D
  exact G.algebraic.injective hd ▸ h

def diff (c : RationalRepresentation G.A₀ V) : Action p n V :=
  let _ := c
  fun i j ↦ lieAction (B := 𝒜) V (G.root i j)

lemma root_bracket {i j k l : Index p n} (e : sign i = sign j) (f : sign k = sign l) :
    ⁅G.root i j,G.root k l⁆ =
      (if j = k then G.root i l else 0) - (if i = l then G.root k j else 0) := by
  apply G.algebraic.injective
  apply G.coords.lie.injective
  change G.coords.lie (G.pair.inclusion ⁅G.root i j,G.root k l⁆) = G.coords.lie (G.pair.inclusion _)
  rw [LieHom.map_lie,LieEquiv.map_lie,G.matrix e,G.matrix f,unitMatrix,unitMatrix,
    Matrix.lie_single_single]
  simp only [Equiv.apply_eq_iff_eq,one_mul,eq_comm (a := l) (b := i),map_sub]
  congr 1
  · split
    · subst j; exact (G.matrix (e.trans f)).symm
    · simp
  · split
    · subst i; exact (G.matrix (f.trans e)).symm
    · simp

lemma bracket (c : RationalRepresentation G.A₀ V) (i j k l : Index p n)
    (e : sign i = sign j) (f : sign k = sign l) (x : V) :
    G.diff c i j (G.diff c k l x) - G.diff c k l (G.diff c i j x) =
      (if j = k then G.diff c i l x else 0) - (if i = l then G.diff c k j x else 0) := by
  let _ := c
  have h := (lieAction (B := 𝒜) V).map_lie (G.root i j) (G.root k l)
  rw [G.root_bracket e f,map_sub] at h
  split_ifs at * <;> simpa only [diff,LieRing.of_associative_ring_bracket,map_zero,
    LinearMap.sub_apply,Module.End.mul_apply,LinearMap.zero_apply] using
    (LinearMap.congr_fun h x).symm

lemma stable_diff (c : RationalRepresentation G.A₀ V) (S : Submodule ℂ V)
    (h : Stable (G.diff c) S) :
    let _ := c
    ∀ D : 𝔨, ∀ x ∈ S, lieAction (B := 𝒜) V D x ∈ S := by
  let _ := c
  intro _ D x hx
  refine G.span_root (fun z ↦ lieAction (B := 𝒜) V z x ∈ S) ?_ ?_ ?_ ?_ D
  · rw [map_zero,LinearMap.zero_apply]; exact S.zero_mem
  · intro a b ha hb; rw [map_add,LinearMap.add_apply]; exact S.add_mem ha hb
  · intro a b hb; rw [map_smul,LinearMap.smul_apply]; exact S.smul_mem _ hb
  · exact fun i j e ↦ h _ _ e x hx

lemma simple_diff (τ : CompactType G.A₀) {S : Submodule ℂ (Fin τ.dim → ℂ)}
    (hs : Stable (G.diff τ.action) S) (hn : S ≠ ⊥) : S = ⊤ := by
  let _ := τ.action
  let _ := Aq.finiteTangent G.pair
  let N := lieStableSubcomoduleOfConnected G.algebraic.separates (Aq.CompactProduct.connectedPair G)
    S (G.stable_diff τ.action S hs)
  rcases τ.simple.2 N with hb|ht
  · exact False.elim (hn (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hb))
  exact TauCeti.Subcomodule.toSubmodule_eq_top.mpr ht

lemma colinear (c : RationalRepresentation G.A₀ V) (d : RationalRepresentation G.A₀ W)
    {f : V →ₗ[ℂ] W} (hf : Intertwines (G.diff c) (G.diff d) f) :
    (f.rTensor (𝒜)).comp c.coact = d.coact.comp f := by
  let _ := c
  let _ := d
  let _ := Aq.finiteTangent G.pair
  apply colinear_of_lieIntertwining_of_connected G.algebraic.separates (Aq.CompactProduct.connectedPair G)
  intro D x
  refine G.span_root (fun z ↦ f (lieAction (B := 𝒜) V z x) =
    lieAction (B := 𝒜) W z (f x)) ?_ ?_ ?_ ?_ D
  · simp
  · intro a b ha hb; simp only [map_add,LinearMap.add_apply,ha,hb]
  · intro a b hb; simp only [map_smul,LinearMap.smul_apply,hb]
  · exact fun i j e ↦ hf ⟨(i,j),e⟩ x

lemma rep_top (μ : Dominant p n) :
    ∃ v ∈ Compact.highest (G.diff (G.rep μ).action) μ, v ≠ 0 := by
  let _ := (G.rep μ).action
  obtain ⟨v,hv,hd,hk⟩ := G.coords.highest_units G.highest μ.val μ.property
  refine ⟨v,?_,hv⟩
  intro i j he
  split
  · subst j
    let d : Fin (p+n) → ℂ := fun a ↦ if a = finSumFinEquiv i then 1 else 0
    have heq : G.coords.compactMatrixMap (G.root i i) = Matrix.diagonal d := by
      change G.coords.lie (G.pair.inclusion _) = _
      rw [G.matrix rfl]
      ext a b
      simp [unitMatrix,Matrix.single_apply,Matrix.diagonal_apply,d]
      split_ifs <;> grind
    have h := hd _ _ heq
    simp only [d,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      UnitaryWeight.matrixEntry,Equiv.symm_apply_apply] at h
    cases i <;> exact h
  · rename_i hn
    rw [zero_smul]
    have hl : finSumFinEquiv i < finSumFinEquiv j := by
      rcases i with i|i <;> rcases j with j|j <;> try exact False.elim he
      all_goals
        have ht := Split.idx_lt he hn
        simp [Split.idx] at ht
        apply Fin.lt_def.mpr; simp [finSumFinEquiv]; omega
    exact hk _ _ _ hl (G.matrix (same_row he))

lemma int_stable (c : RationalRepresentation G.A₀ V) :
    Stable (G.diff c) (Submodule.span ℂ {v | IntegralVector (G.diff c) v}) := by
  intro i j e v hv
  apply (show Submodule.span ℂ {v | IntegralVector (G.diff c) v} ≤
    (Submodule.span ℂ {v | IntegralVector (G.diff c) v}).comap (G.diff c i j) from ?_) hv
  refine Submodule.span_le.mpr ?_
  rintro x ⟨z,hz⟩
  change G.diff c i j x ∈ Submodule.span ℂ {v | IntegralVector (G.diff c) v}
  refine Submodule.subset_span ⟨fun k ↦ z k + (if k = i then 1 else 0) -
    (if k = j then 1 else 0),fun k ↦ ?_⟩
  rw [sub_eq_iff_eq_add.mp (G.bracket c k k i j rfl e x),hz,map_smul]
  split_ifs <;> subst_vars <;> simp [*,add_smul,sub_smul] <;> abel

lemma rep_integral (τ : CompactType G.A₀) (v : Fin τ.dim → ℂ) :
    v ∈ Submodule.span ℂ {x | IntegralVector (G.diff τ.action) x} := by
  let _ := τ.action
  obtain ⟨μ,hμ,b,hb⟩ := G.highest.2 τ
  let m : Dominant p n := ⟨μ,hμ⟩
  let _ := (G.rep m).action
  let F : TauCeti.Comodule.Hom ℂ (𝒜) (Fin τ.dim → ℂ) (Fin (G.rep m).dim → ℂ) :=
    ⟨b.toLinearMap,hb.symm⟩
  obtain ⟨x,hx,hn⟩ := G.rep_top m
  obtain ⟨y,hy⟩ := b.surjective x
  have hny : y ≠ 0 := fun e ↦ hn (by rw [← hy,e,map_zero])
  have he : IntegralVector (G.diff τ.action) y := by
    choose z hz using entry_integral m
    refine ⟨z,fun i ↦ b.injective ?_⟩
    have h := differential_natural (G.root i i) F y
    change G.diff (G.rep m).action i i (b y) = b (G.diff τ.action i i y) at h
    rw [← h,hy,Split.top_wt hx i,hz,map_smul,hy,Complex.ofReal_intCast]
  rw [G.simple_diff τ (G.int_stable τ.action) ((Submodule.ne_bot_iff _).mpr
    ⟨y,Submodule.subset_span he,hny⟩)]
  exact Submodule.mem_top

lemma rational_diff (c : RationalRepresentation G.A₀ V) : Rational (G.diff c) := by
  let _ := c
  refine ⟨G.bracket c,?_,?_⟩
  · intro x
    obtain ⟨S,hS,hx⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := 𝒜) x
    exact ⟨S.toSubmodule,hx,fun i j _ y hy ↦
      S.rid_lTensor_coact_mem (tangentFunctional (𝒜) (G.root i j)) hy,hS⟩
  · suffices h : ⊤ ≤ Submodule.span ℂ {v | IntegralVector (G.diff c) v} from
      fun x ↦ h Submodule.mem_top
    rw [← CompactType.iSup_isotypic_eq_top c G.algebraic.linearReductivity]
    refine iSup_le fun τ ↦ ?_
    let _ := τ.action
    unfold CompactType.isotypic
    refine iSup_le fun F ↦ ?_
    rintro _ ⟨x,rfl⟩
    apply (show Submodule.span ℂ {x | IntegralVector (G.diff τ.action) x} ≤
      (Submodule.span ℂ {v | IntegralVector (G.diff c) v}).comap F.toLinearMap from ?_)
      (G.rep_integral τ x)
    refine Submodule.span_le.mpr ?_
    rintro y ⟨z,hz⟩
    change F.toLinearMap y ∈ Submodule.span ℂ {v | IntegralVector (G.diff c) v}
    refine Submodule.subset_span ⟨z,fun i ↦ ?_⟩
    exact (differential_natural (G.root i i) F y).trans
      ((congrArg F.toLinearMap (hz i)).trans (map_smul _ _ _))

end UnitaryPair
end Upq
