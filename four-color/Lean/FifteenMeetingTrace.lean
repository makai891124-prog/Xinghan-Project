import FifteenMeetingLocal

/-!
位置传递的完整性。由面内两条偏移边相接与反向步骤生成的等价关系，恰好是两端居中分量的无序对相同。这个结论对尚未通过奇圈检验的居中表也成立。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

open Classical

inductive Link (fs : List (Face S)) (v : S → S → Bool) : S → S → S → S → Prop
  | start (i j : S) : Link fs v i j i j
  | back (i j : S) : Link fs v i j j i
  | atFace {i j k : S} : CyclicFace fs i j k → v i j=true → v j k=true → Link fs v i j j k
  | turn {i j a b : S} : Link fs v i j a b → Link fs v a b i j
  | add {i j a b c d : S} : Link fs v i j a b → Link fs v a b c d → Link fs v i j c d

theorem on_path (r : Eliminate.validFaces G fs) (u : Symmetric G v)
    (m : Centered fs v) (l : Link fs v i j a b) : Band G v i j a b := by
  induction l with
  | start => exact reflexive ..
  | back => exact .inr ⟨rfl,rfl⟩
  | atFace t x y =>
    have k := (Gauge.tri_edges r t).2.2
    exact .inr ⟨(blocks u ⟨k,agree_face m t x y⟩).symm,rfl⟩
  | turn _ h => exact sym h
  | add _ _ h k => exact chain h k

noncomputable def traced (fs : List (Face S)) (v : S → S → Bool) (a b i j : S) :=
  v i j && decide (Link fs v a b i j)

theorem traced_follows (u : Symmetric G v) (a b : S) :
    Follows G fs v (traced fs v a b) := by
  refine ⟨fun i j e => by simp [traced,e.2],?_,?_⟩
  · intro x y e
    have z : Link fs v a b x y ↔ Link fs v a b y x :=
      ⟨fun k => k.add (.back _ _),fun k => k.add (.back _ _)⟩
    simp [traced,z,u _ _ e]
  intro x y z t k l
  have s := Link.atFace t k l
  have q : Link fs v a b x y ↔ Link fs v a b y z :=
    ⟨fun h => h.add s,fun h => h.add s.turn⟩
  simp [traced,k,l,q]

theorem same (r : Eliminate.validFaces G fs) (g : Gauge.exact_table G fs)
    (u : Symmetric G v) (m : Centered fs v) (e : Side G v i j) (t : Side G v a b) :
    Band G v i j a b ↔ Link fs v i j a b := by
  refine ⟨?_,on_path r u m⟩
  intro z
  have q := (local_exact r g u m).mp (traced_follows u i j)
  have s := q.2 i j a b e t z
  have m₀ : Link fs v i j i j := .start _ _
  simpa [traced,e.2,t.2,m₀] using s

end Xinghan.Marked.Meeting
