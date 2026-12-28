import FifteenSeal
import FifteenSearch

/-!
把原工程的每张三角面换成一个三价点。共边的两个面使用同一个无向边名。
这是与原工程之间的双向证明，无论哪一侧都没有添加预先存在的解作为前提。
-/

namespace Xinghan.Marked

open Classical
open Xinghan.Reduction
open Xinghan.Ten (Face Edge)
open Xinghan.Shadow (Seat)
open Xinghan.Joint
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Boundary (Color Colorable)

variable {V : Type} {G : Graph V} {v x y u : V} {Y : Seat → V} {s : List V}
  {fs : List (Face V)}

noncomputable def key (s : List V) (x y : V) : Edge V :=
  if s.idxOf x < s.idxOf y then (x,y) else (y,x)

theorem key_symm (p : Supports G s) (e : G.edge x y) : key s x y = key s y x := by
  have h := Gauge.index_distinct p e
  unfold key
  split <;> split <;> first | rfl | omega

noncomputable def dualStar (s : List V) (t : Face V) : Star (Edge V) :=
  (key s t.1 t.2.1, key s t.2.1 t.2.2, key s t.2.2 t.1)

noncomputable def dual (s : List V) (fs : List (Face V)) := fs.map (dualStar s)

def dir (a b : Color) : P :=
  if a.1 = b.1 then .z else if a.2 = b.2 then .a else .b

def level : P → Int
  | .z => 0
  | .a => 1
  | .b => 2

theorem level_inj (i j : P) : level i = level j ↔ i = j := by cases i <;> cases j <;> decide

theorem level_res (i : P) : level i % 3 = level i := by cases i <;> rfl

theorem level_dir (a b : Color) : level (dir a b) = Gauge.direction a b := by
  unfold dir Gauge.direction
  split
  · rfl
  split <;> rfl

theorem dir_sym (a b : Color) : dir a b = dir b a :=
  (level_inj _ _).mp (by rw [level_dir,level_dir,Gauge.dir_symm])

theorem dir_ne {a b c : Color} (e : a ≠ b) (f : a ≠ c) (h : b ≠ c) :
    dir a b ≠ dir a c := by
  intro eq
  apply h
  apply Gauge.dir_injective e f
  rw [← level_dir,← level_dir,eq]

def encode (p : V → Color) (e : Edge V) := dir (p e.1) (p e.2)

theorem encode_key (p : V → Color) (s : List V) (x y : V) :
    encode p (key s x y) = dir (p x) (p y) := by
  rw [key]; split
  · rfl
  exact dir_sym _ _

theorem into_dual (s : List V) (r : validFaces G fs) {p : V → Color}
    (h : Xinghan.Boundary.Proper G.edge p) : Proper (dual s fs) (encode p) := by
  intro t ht
  obtain ⟨⟨a,b,c⟩,m,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,l,w⟩ := r _ m
  have ab : p a ≠ p b := h _ _ u
  have bc : p b ≠ p c := h _ _ l
  have ca : p c ≠ p a := h _ _ w
  simp only [passes,dualStar,encode_key,sum_zero_iff,distinct]
  exact ⟨by rw [dir_sym]; exact dir_ne ab.symm bc ca.symm,
    by rw [dir_sym]; exact dir_ne bc.symm ca ab.symm,
    by rw [dir_sym]; exact dir_ne ca.symm ab bc.symm⟩

theorem cyclic_proper {c : Edge V → P} (h : Proper (dual s fs) c)
    (t : CyclicFace fs x y u) :
    distinct (c (key s x y)) (c (key s y u)) (c (key s u x)) := by
  have k (a b d : V) (m : (a,b,d) ∈ fs) :
      distinct (c (key s a b)) (c (key s b d)) (c (key s d a)) :=
    (sum_zero_iff _ _ _).mp (h _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  rcases t with m|m|m
  · exact k _ _ _ m
  · obtain ⟨a,b,d⟩ := k _ _ _ m; exact ⟨d,a,b⟩
  obtain ⟨a,b,d⟩ := k _ _ _ m; exact ⟨b,d,a⟩

theorem dual_frames (p : Supports G s) (r : validFaces G fs) {c : Edge V → P}
    (h : Proper (dual s fs) c) :
    Gauge.local_frames fs (fun x y => level (c (key s x y))) := by
  constructor
  · intro a b u m
    have t := (cyclic_proper h m).2.2
    have q := mt (level_inj _ _).mp t
    have e := (Gauge.tri_edges r m).2.2
    rw [Gauge.turn,key_symm p (G.symm e)]
    have k := level_res (c (key s u a))
    have l := level_res (c (key s a b))
    omega
  intro a b u m
  obtain ⟨i,j,k⟩ := cyclic_proper h m
  obtain ⟨e,_,w⟩ := Gauge.tri_edges r m
  rw [Gauge.turn,Gauge.turn,key_symm p (G.symm w),key_symm p (G.symm e)]
  apply Gauge.different_turn
  · rw [level_res,level_res,ne_eq,level_inj]; exact Ne.symm k
  · rw [level_res,level_res,ne_eq,level_inj]; exact Ne.symm j
  rw [level_res,level_res,ne_eq,level_inj]; exact Ne.symm i

theorem dual_iff (p : Supports G s) (r : validFaces G fs) (e : Gauge.exact_table G fs) :
    Colorable G.edge ↔ ∃ c, Proper (dual s fs) c := by
  constructor
  · rintro ⟨f,h⟩; exact ⟨_,into_dual s r h⟩
  rintro ⟨c,h⟩
  exact (Gauge.color_iff e r).mpr ⟨_,dual_frames p r h⟩

noncomputable def web (s : List V) (v : V) (Y : Seat → V) (fs : List (Face V)) :=
  dual s (sealedFaces v Y fs)

theorem scene_iff (m : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ ∃ d, build (web s v Y fs) = some d := by
  rw [build_iff,double_iff m.wheel.rim rfl]
  exact dual_iff m.supp (seal_real m) (seal_exact m)

def MarkedGoal := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
    ∃ d, build (web s v Y fs) = some d

theorem four_iff_build : FourColor ↔ MarkedGoal := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs m
    exact (scene_iff m).mp (h V G s v Y fs m)
  intro h V G s v Y fs m
  exact (scene_iff m).mpr (h V G s v Y fs m)

end Xinghan.Marked
