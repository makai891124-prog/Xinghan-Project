import FifteenOriginLift
import FifteenDual

/-!
把面表上的二倍奇面积和已定义的环带乘积求值 Z 接在一起。奇面积见证只需在所给三角面检验。反向需要已有的 exact_table 假设。没有把 Z 写成原点的非零求值。
-/
namespace Xinghan.Marked.Moving

open Classical
open Xinghan.Reduction Xinghan.Ten Xinghan.Joint
open Xinghan.Joint.Eliminate (validFaces)
open Compass

variable {S T : Type} {G : Graph S} {s : List S} {fs : List (Face S)}
variable {a : T → Nat → S} {n : T → Nat} {x y : S → Int}

def OddTriangles (fs : List (Face S)) (x y : S → Int) :=
  ∀ i j k, (i,j,k) ∈ fs → low (twiceArea (by decide : 0 < 3) (tri i j k) x y) = true

theorem triangles_of_area (r : validFaces G fs) (h : ParityArea G.edge x y) :
    OddTriangles fs x y := by
  intro i j k m
  obtain ⟨p,q,z⟩ := r _ m
  refine (triangle _ _ _ _ _).mpr ?_
  have u := forced_good _ _ h
  exact ⟨u _ _ ⟨p,_,q,z⟩,u _ _ ⟨q,_,z,p⟩,u _ _ ⟨z,_,p,q⟩⟩

theorem by_triangle (s : List S) (t : OddTriangles fs x y) :
    Proper (dual s fs) (Marked.encode (fun i => bits (parityLabel x y i))) := by
  intro z hz
  obtain ⟨⟨i,j,k⟩,m,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a,b,c⟩ := (triangle x y i j k).mp (t _ _ _ m)
  have u := mt (@bits_inj (parityLabel x y i) (parityLabel x y j)) a
  have v := mt (@bits_inj (parityLabel x y j) (parityLabel x y k)) b
  have w := mt (@bits_inj (parityLabel x y k) (parityLabel x y i)) c
  simp only [passes,dualStar,encode_key,sum_zero_iff,Marked.distinct]
  exact ⟨by rw [dir_sym]; exact dir_ne (Ne.symm u) v (Ne.symm w),
    by rw [dir_sym]; exact dir_ne (Ne.symm v) w (Ne.symm u),
    by rw [dir_sym]; exact dir_ne (Ne.symm w) u (Ne.symm v)⟩

theorem dots_from_odd (s : List S) (t : OddTriangles fs x y) :
    ∃ d, build (dual s fs) = some d ∧ Z (names (dual s fs)) (dual s fs) d = 1 := by
  obtain ⟨d,z⟩ := (build_iff _).mpr ⟨_,by_triangle s t⟩
  exact ⟨d,z,build_sound _ z⟩

theorem area_from_dots (p : Supports G s) (r : validFaces G fs)
    (e : Gauge.exact_table G fs) {d : Edge S → P} (h : build (dual s fs) = some d) :
    ∃ X Y, ParityArea G.edge X Y :=
  (for_graph G).mp ((dual_iff p r e).mpr ((build_iff _).mp ⟨d,h⟩))

theorem odd_iff (p : Supports G s) (r : validFaces G fs) (e : Gauge.exact_table G fs) :
    (∃ X Y, OddTriangles fs X Y) ↔ ∃ d, build (dual s fs) = some d := by
  constructor
  · rintro ⟨X,Y,t⟩; exact (build_iff _).mpr ⟨_,by_triangle s t⟩
  rintro ⟨d,h⟩
  obtain ⟨X,Y,t⟩ := area_from_dots p r e h
  exact ⟨_,_,triangles_of_area r t⟩

theorem tapes_iff (p : Supports G s) (r : validFaces G fs) (e : Gauge.exact_table G fs)
    (c : CoversSpace G.edge a n) :
    (∃ u v, Dual G.edge a n u v) ↔ ∃ d, build (dual s fs) = some d := by
  rw [← by_tapes c (irreflexive G) (reversible G),← colors,dual_iff p r e,build_iff]

theorem goal_eq : area_goal ↔ MarkedGoal := bridge.symm.trans four_iff_build

end Xinghan.Marked.Moving
