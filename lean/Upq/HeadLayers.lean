import Upq.HeadLowerings

/-! # The subspaces with a fixed first coordinate -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}
namespace HeadFace
variable (F : HeadFace L M b)

def layer (d : ℕ) := Submodule.span ℂ {v | F.Word d v}

theorem layer_weight {d : ℕ} {v} (hv : v ∈ F.layer d) (hm : M.Rational) :
    M.E 0 0 v = ((b:ℂ)-d) • v := by
  exact LinearMap.eqOn_span (f := M.E 0 0) (g := ((b:ℂ)-d) • LinearMap.id)
    (fun _ h ↦ Word.level h hm) hv

theorem in_layer {δ : Weight n} (hl : L.Simple δ) (hm : M.Simple (frontWeight δ b))
    {d : ℕ} {v} (hv : M.E 0 0 v = ((b:ℂ)-d) • v) : v ∈ F.layer d := by
  let U := Module.End.eigenspace (M.E 0 0) ((b:ℂ)-d)
  have hU (y : M.V) (hy : y ∈ U) : M.E 0 0 y = ((b:ℂ)-d) • y :=
    Module.End.mem_eigenspace_iff.mp hy
  have hle : F.words ≤ F.layer d ⊔ Uᗮ := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hw⟩
    by_cases h : m = d
    · subst m
      exact Submodule.mem_sup_left (Submodule.subset_span hw)
    apply Submodule.mem_sup_right
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    have he := hm.rational.hermitian 0 0 y w
    rw [hU y hy,hw.level hm.rational,inner_smul_left,inner_smul_right,map_sub,map_intCast,
      map_natCast] at he
    have hn : (b:ℂ)-d ≠ (b:ℂ)-m := by
      intro e
      exact h (by exact_mod_cast (sub_right_injective e).symm)
    exact (mul_eq_mul_right_iff.mp he).resolve_left hn
  rw [F.words_top hl hm] at hle
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top (x := v)))
  have hy' : y ∈ U := by
    have ha : x+y ∈ U := Module.End.mem_eigenspace_iff.mpr hv
    have hb : x ∈ U := Module.End.mem_eigenspace_iff.mpr (F.layer_weight hx hm.rational)
    simpa using U.sub_mem ha hb
  have h₀ := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hy y hy')
  rwa [h₀,add_zero]

theorem layer_zero {v} (hv : v ∈ F.layer 0) : ∃ y, F.f y = v := by
  change v ∈ LinearMap.range F.f
  refine (Submodule.span_le (p := LinearMap.range F.f) (s := {x | F.Word 0 x})).mpr ?_ hv
  intro x hx
  cases (show F.Word 0 x from hx) with
  | top y => exact ⟨y,rfl⟩

theorem lower_single (i : Fin n) (y : L.V) :
    F.lower (L.insertAt i y) = M.E i.succ 0 (F.f y) := by
  simp only [F.lower_apply,L.insert_apply,apply_ite F.f,apply_ite (M.E _ _),map_zero,
    sum_ite_eq,mem_univ,if_true]

theorem layer_one {v} (hv : v ∈ F.layer 1) : ∃ y, F.lower y = v := by
  change v ∈ LinearMap.range F.lower
  refine (Submodule.span_le (p := LinearMap.range F.lower) (s := {x | F.Word 1 x})).mpr ?_ hv
  intro x hx
  cases (show F.Word 1 x from hx) with
  | step h i =>
    cases h with
    | top y => exact ⟨_,F.lower_single i y⟩

end HeadFace
end Upq.Angular.Space
