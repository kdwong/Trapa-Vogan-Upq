import Upq.GramQuotient

/-! # Linear combinations of two families with the same coefficients -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A pair of vectors belongs to this relation if it is a linear
combination of corresponding pairs in the two families. -/
inductive JointSpan (f : I → V) (g : I → W) : V → W → Prop
  | basic (i) : JointSpan f g (f i) (g i)
  | zero : JointSpan f g 0 0
  | add {v v' w w'} : JointSpan f g v w → JointSpan f g v' w' → JointSpan f g (v+v') (w+w')
  | smul (a : ℂ) {v w} : JointSpan f g v w → JointSpan f g (a • v) (a • w)

namespace JointSpan
variable {f : I → V} {g : I → W} {v : V} {w : W}

theorem stable {A : Module.End ℂ V} {B : Module.End ℂ W}
    (h : JointSpan f g v w) (he : ∀ i, JointSpan f g (A (f i)) (B (g i))) :
    JointSpan f g (A v) (B w) := by
  induction h with
  | basic i => exact he i
  | zero => rw [map_zero,map_zero]; exact zero
  | add _ _ ih ih' => rw [map_add,map_add]; exact ih.add ih'
  | smul a _ ih => rw [map_smul,map_smul]; exact ih.smul a

theorem mem {S : Submodule ℂ V} {T : Submodule ℂ W}
    (h : JointSpan f g v w) (hs : ∀ i, f i ∈ S) (ht : ∀ i, g i ∈ T) :
    v ∈ S ∧ w ∈ T := by
  induction h with
  | basic i => exact ⟨hs i,ht i⟩
  | zero => exact ⟨S.zero_mem,T.zero_mem⟩
  | add _ _ ih ih' => exact ⟨S.add_mem ih.1 ih'.1,T.add_mem ih.2 ih'.2⟩
  | smul a _ ih => exact ⟨S.smul_mem a ih.1,T.smul_mem a ih.2⟩

def left (f : I → V) (g : I → W) : Submodule ℂ V where
  carrier := {x | ∃ y, JointSpan f g x y}
  zero_mem' := ⟨0,zero⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,ha.add hb⟩
  smul_mem' := by
    rintro c x ⟨a,ha⟩
    exact ⟨_,ha.smul c⟩

theorem pairing {A : Module.End ℂ V} {B : Module.End ℂ W}
    (he : ∀ i j, ⟪A (f i),f j⟫_ℂ = ⟪B (g i),g j⟫_ℂ)
    (h : JointSpan f g v w) {x : V} {y : W} (h' : JointSpan f g x y) :
    ⟪A v,x⟫_ℂ = ⟪B w,y⟫_ℂ := by
  induction h with
  | basic i =>
    induction h' with
    | basic j => exact he i j
    | zero => rw [inner_zero_right,inner_zero_right]
    | add _ _ ih ih' => rw [inner_add_right,inner_add_right,ih,ih']
    | smul a _ ih => rw [inner_smul_right,inner_smul_right,ih]
  | zero => rw [map_zero,map_zero,inner_zero_left,inner_zero_left]
  | add _ _ ih ih' => rw [map_add,map_add,inner_add_left,inner_add_left,ih,ih']
  | smul a _ ih => rw [map_smul,map_smul,inner_smul_left,inner_smul_left,ih]

end JointSpan
end Upq.Hermitian
