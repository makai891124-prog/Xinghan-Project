import FifteenTwigFront

/-!
三条边开树，前缘与两条新边续树，最后在同一圆盘的三次接触处放一个点，收掉整条前缘。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

theorem three_tips (l : List S) (c : S → P) (m : l.length = 3) :
    weigh 0 (tips l) c = wire l c := by
  match l with
  | [a,b,k] =>
    simp only [weigh,tips,List.map_cons,List.map_nil,exposed,mul1,
      show cubeRoot 1 = .a from rfl,three_exposed,wire,add0,assocQ]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at m

theorem two_tips (l v : List S) (c : S → P) (m : l.length = 2) :
    weigh 0 (v::tips l) c = wire (l++v) c := by
  match l with
  | [a,b] =>
    simp only [weigh,tips,List.map_cons,List.map_nil,exposed,mul1,
      show cubeRoot 1 = .a from rfl,three_exposed,wire,add0,List.cons_append,List.nil_append]
    rw [assocQ,plusQ (wire v c),assocQ]
  | [] | [_] | _::_::_::_ => simp at m

variable [DecidableEq S] {d : S → Nat}

theorem one_step {a rest old new : List (List S)} (d : S → Nat)
    (showing : ∀ c u, gates old (put x u c) = gates rest c * exposed u a c)
    (partialSum : ∀ c, weigh (d x) a c * gates rest c = gates new c) :
    doubled (x::s) old d = doubled s new d := by
  rw [doubled,doubled,read,read_factor]
  congr 1
  funext c
  simp only [showing,step_scale]
  rw [prodQ,cupShift]
  exact partialSum c

theorem start_tree (g : S → S → Bool) (f : x ∉ s) (m : (near g x s).length = 3)
    (zero : d x = 0) :
    doubled (x::s) (edges g (x::s)) d =
    doubled s (front g [x] s :: edges g s) d := by
  apply one_step _ (out_gate _ f)
  intro c
  rw [zero,three_tips _ _ m,gates,front_one]

theorem grow_tree (h : Simple g) (f : x ∉ s)
    (one : (near g x t).length = 1) (two : (near g x s).length = 2) (zero : d x = 0) :
    doubled (x::s) (front g t (x::s) :: edges g (x::s)) d =
    doubled s (front g (x::t) s :: edges g s) d := by
  apply one_step _ (both_gates h f (Or.inl one))
  intro c
  rw [zero,two_tips _ _ _ two,gates,front]

theorem shut_tree (h : Simple g) (f : x ∉ s)
    (m : (near g x t).length = 3) (n : (near g x s).length = 0) (dot : d x = 1) :
    doubled (x::s) (front g t (x::s) :: edges g (x::s)) d =
    doubled s (edges g s) d := by
  apply one_step _ (both_gates h f (Or.inr m))
  intro c
  rw [dot,List.length_eq_zero_iff.mp n]
  simp only [tips,List.map_nil,weigh,exposed,mul1,show cubeRoot 2 = .b from rfl,
    one_exposed,one_mul]

end Xinghan.Marked.Twig
